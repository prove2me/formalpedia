-- Prove2me | Theorems.hex_f3.hex_19.Thm_Formalism_MainNotions_LiftingTheory_lqb_lifts
-- name    : Formalism.MainNotions.LiftingTheory.lqb_lifts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:19:26.494144+00:00
-- url     : https://prove2.me/theorems/f3193c1d-f638-5def-a24d-29e61ae822b5
-- title:
--   Lifting Theory: lqb lifts
-- statement:
--   The Lifting Theory construction uses the lqb lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4254-L4351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4254-L4351

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA

theorem Formalism.MainNotions.LiftingTheory.lqb_lifts (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = W.s)
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L) (M : ℕ)
    (g₀ : liftb_Good W T₀ M) (g₁ : liftb_Good W T₁ M) (c2 : IsCrys PD T₂.ρ)
    (hE : lqb_DDLeft W ι π) (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (e : ℕ)
    (jumps : Finset ℤ)
    (hQ : ∃ w : LetA O n, W.γA W.gam W.Q = w * W.Q ∧ w - 1 ∈ Ideal.span {W.X})
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π M)
    (hCK : ∀ y ∈ W.N T₂, ∃ x ∈ W.N T₁, W.map π x = (PD.p ^ e : ℕ) • y)
    (hj : ∀ a ∈ Formalism.MainNotions.DeltaInvariantLattices.Jumps (PD := PD) T₀, a ∈ jumps)
    (hss : 1 ≤ M → Formalism.MainNotions.DeltaInvariantLattices.SSEig W T₀ (Formalism.MainNotions.DeltaInvariantLattices.invN W T₀ (W.Q ^ M)) (W.N T₀)
      {c | ∃ a ∈ Formalism.MainNotions.DeltaInvariantLattices.Jumps (PD := PD) T₀, ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧
        c = (Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-(a + j))})
    (hC : liftb_Complete W T₀) (hR : liftb_RegXQ W T₀) (h6 : Formalism.MainNotions.DeltaInvariantLattices.wachSaturated W T₀) :
    ∀ y z : W.DD T₂, W.Q ^ M • y ∈ W.N T₂ → (∃ m ∈ W.N T₂, z = W.X • m) → (y, z) ∈ W.divisibleCocycles T₂ →
      ∃ y₁ z₁ : W.DD T₁, W.Q ^ M • y₁ ∈ W.N T₁ ∧ (∃ m ∈ W.N T₁, z₁ = W.X • m) ∧
        (y₁, z₁) ∈ W.divisibleCocycles T₁ ∧
        W.map π y₁ = (PD.p ^ (e + Formalism.LIFT.eU PD.p M W.s (JSet jumps M)) : ℕ) • y ∧
        W.map π z₁ = (PD.p ^ (e + Formalism.LIFT.eU PD.p M W.s (JSet jumps M)) : ℕ) • z := by sorry
