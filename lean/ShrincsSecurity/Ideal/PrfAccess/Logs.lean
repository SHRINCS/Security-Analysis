module

public import ShrincsSecurity.Ideal.PrfAccess.Game

/-!
# The keys queried by the lazy game

`SHRINCS-Security-Analysis.pdf`, Theorem 4.1, terms `ξ/|K|`: in the lifted game the forger
queries `PRF` and `PRF_msg` at most `ξ` times each, so the handler `simX` records at most `ξ` keys
of each kind (`simX_logs_le`), on every execution of the experiment (`logs_le_of_mem_expLogs`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open scoped Classical

namespace ShrincsSecurity.Ideal

open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] [DecidableEq Msg] in
/-- One step of `simX` records one key exactly on a keyed query of the corresponding kind. -/
theorem simX_step_logs (k : K) (t : (ISpecX K Yt Dg MB yb Msg).Domain) (s : KSt K Yt MB)
    {z : (ISpecX K Yt Dg MB yb Msg).Range t × KSt K Yt MB}
    (hz : z ∈ support ((simX K Yt Dg MB yb Msg k t).run s)) :
    z.2.logP.length = s.logP.length + (if IsPrfXQ K Yt Dg MB yb Msg t then 1 else 0) ∧
      z.2.logM.length = s.logM.length + (if IsPrfMsgXQ K Yt Dg MB yb Msg t then 1 else 0) := by
  rcases t with t | x | x
  · simp only [simX, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp [IsPrfXQ, IsPrfMsgXQ]
  · simp only [simX, lazyP, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [IsPrfXQ, IsPrfMsgXQ, KSt.recP]
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz
      simp [IsPrfXQ, IsPrfMsgXQ, KSt.recP, KSt.putP]
  · simp only [simX, lazyM, StateT.run_mk] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [IsPrfXQ, IsPrfMsgXQ, KSt.recM]
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, _, rfl⟩ := hz
      simp [IsPrfXQ, IsPrfMsgXQ, KSt.recM, KSt.putM]

omit [Fintype K] [SampleableType K] [Fintype Yt] [Fintype Dg] [DecidableEq Dg]
  [SampleableType Dg] [DecidableEq Msg] in
/-- **`simX` records at most as many keys as the forger's budgets.** -/
theorem simX_logs_le (k : K) {α : Type} (oa : OracleComp (ISpecX K Yt Dg MB yb Msg) α) :
    ∀ {n m : ℕ}, oa.IsQueryBoundP (IsPrfXQ K Yt Dg MB yb Msg) n →
      oa.IsQueryBoundP (IsPrfMsgXQ K Yt Dg MB yb Msg) m → ∀ (s : KSt K Yt MB),
      ∀ z ∈ support ((simulateQ (simX K Yt Dg MB yb Msg k) oa).run s),
        z.2.logP.length ≤ s.logP.length + n ∧ z.2.logM.length ≤ s.logM.length + m := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n m _ _ s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t mx ih =>
    intro n m hP hM s z hz
    rw [isQueryBoundP_query_bind_iff] at hP hM
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    obtain ⟨h1, h2⟩ := simX_step_logs k t s hp
    have := ih p.1 (hP.2 p.1) (hM.2 p.1) p.2 z hz
    by_cases ht : IsPrfXQ K Yt Dg MB yb Msg t
    · have hn := hP.1.resolve_left (not_not.2 ht)
      by_cases ht' : IsPrfMsgXQ K Yt Dg MB yb Msg t
      · have hm := hM.1.resolve_left (not_not.2 ht')
        simp only [ht, ht', ite_true] at h1 h2 this
        exact ⟨by omega, by omega⟩
      · simp only [ht, ht', ite_true, ite_false] at h1 h2 this
        exact ⟨by omega, by omega⟩
    · by_cases ht' : IsPrfMsgXQ K Yt Dg MB yb Msg t
      · have hm := hM.1.resolve_left (not_not.2 ht')
        simp only [ht, ht', ite_true, ite_false] at h1 h2 this
        exact ⟨by omega, by omega⟩
      · simp only [ht, ht', ite_false] at h1 h2 this
        exact ⟨by omega, by omega⟩

variable {qs qh L ξ : ℕ}

omit [DecidableEq Dg] [SampleableType Dg] [DecidableEq Msg] in
/-- **On every execution of the lazy experiment the forger has queried at most `ξ` keys of each
kind.** -/
theorem logs_le_of_mem_expLogs (A : IdealForgerX K Yt Dg MB yb Msg qs qh L ξ)
    {ks : KSt K Yt MB}
    (hks : some ks ∈ support (expLogs enc A fun _ => simX K Yt Dg MB yb Msg)) :
    ks.logP.length ≤ ξ ∧ ks.logM.length ≤ ξ := by
  unfold expLogs at hks
  rw [mem_support_bind_iff] at hks
  obtain ⟨⟨sh, st⟩, -, hks⟩ := hks
  dsimp only at hks
  split_ifs at hks with hv
  · rw [mem_support_bind_iff] at hks
    obtain ⟨⟨pk, sk, s₀⟩, -, hks⟩ := hks
    rw [mem_support_bind_iff] at hks
    obtain ⟨⟨⟨out, ks'⟩, t⟩, hx, hks⟩ := hks
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hks
    subst hks
    have h1 := mem_support_of_mem_support_simulateQ_run _ _ _ hx
    have h2 := support_simulateQ_subset _ _ (support_simulateQ_subset _ _ h1)
    have := simX_logs_le pk.1.k _ (A.prfBound st sh _) (A.prfMsgBound st sh _) _ _ h2
    simpa [KSt.init] using this
  · simp at hks

end ShrincsSecurity.Ideal

end
