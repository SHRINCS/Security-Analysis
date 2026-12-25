module

public import ShrincsSecurity.Ideal.Primitives

/-!
# Challenge tweaks in range

The ideal `Th` reads its table at the encoded address `encA t` (`Ideal/Primitives.lean`), which
is injective on in-range addresses and sends every out-of-range address to one extra point. A
challenge at an out-of-range tweak could share that point with a collection query, so the
ideal-model bounds of the collection games assume that every challenge query of the reduction's
first stage names an in-range tweak. These predicates state it for the two shapes of challenge
oracle: `(tweak, message)` (SM-TCR, S-TCR(Prop), SM-TCR-EXCL, SM-DSPR) and `tweak` (SM-UD,
SM-PRE). The domain of a first stage is `ℕ ⊕ (challenge ⊕ collection)`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace ShrincsSecurity.Ideal

open SLHDSA (Adrs)

/-- A query of a first stage whose challenge oracle takes `(tweak, message)` names an in-range
tweak if it is a challenge query. -/
def ChalInRange₂ {M ι : Type} : ℕ ⊕ ((Adrs × M) ⊕ ι) → Prop
  | .inr (.inl tm) => InRange tm.1
  | _ => True

/-- A query of a first stage whose challenge oracle takes a tweak names an in-range tweak if it is
a challenge query. -/
def ChalInRange₁ {ι : Type} : ℕ ⊕ (Adrs ⊕ ι) → Prop
  | .inr (.inl t) => InRange t
  | _ => True

end ShrincsSecurity.Ideal

end
