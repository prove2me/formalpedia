-- Prove2me | Theorems.hex_e6.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_repVV_zero_coord
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.repVV_zero_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:00:40.132807+00:00
-- url     : https://prove2.me/theorems/e6b08463-a972-541e-977a-86d19664455a
-- title:
--   Frobenius Power Series: rep VV zero coord
-- statement:
--   The Frobenius Power Series construction uses the rep VV zero coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/AcoordSumVecMul.lean#L67-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/AcoordSumVecMul.lean#L67-L293

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers Formalism.MainNotions.UnusedSlot80.SatW Formalism.MainNotions.UnusedSlot80.SatPW

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.repVV_zero_coord [FiniteDimensional Qp LL] (W : LocWach PD LL O v n)
    (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hinj : Function.Injective (algebraMap O LL))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (c' : ZMod n) (e M : ℕ) (hM : 1 ≤ M) (Λ : LetA O n)
    (hΛ : Λ ∈ W.AΔ) (hΛu : IsUnit (algebraMap (LetA O n) W.EE Λ))
    (hN : ∃ N : ℕ, ∃ w ∈ W.AΔ, ((W.φA ^ e) W.π₀) ^ N = W.π₀ * Λ ^ 2 * w)
    {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL) (hb : IsHor W T c' b sol)
    (g : Fin d → W.EE) (hg : RepVV W T c' e M Λ b sol 0 g) :
    ∃ K : ℕ, ∀ k, ∃ u ∈ W.AΔ,
      algebraMap (LetA O n) W.EE (letE (c' + (e : ZMod n))) * (lE W K * g k) =
        algebraMap (LetA O n) W.EE (letE (c' + (e : ZMod n)) * (W.π₀ * Λ) * u) := by sorry
