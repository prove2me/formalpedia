-- Prove2me | Theorems.hex_fd.hex_d2.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_uniformizer_unit_of_binomial_ring
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.uniformizer_unit_of_binomial_ring
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:04:30.147856+00:00
-- url     : https://prove2.me/theorems/fdd265ae-8ebc-5b4b-b851-c42abc950a0d
-- title:
--   truncated Series Data: uniformizer unit of binomial ring
-- statement:
--   The truncated Series Data construction uses the uniformizer unit of binomial ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerMulOfConstantCoeffZero.lean#L296-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerMulOfConstantCoeffZero.lean#L296-L314

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.uniformizer_unit_of_binomial_ring [IsDomain O] [CharZero O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : ((PD.p : ℕ) : O) ≠ 0)
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) {R : Type} [CommRing R] [BinomialRing R] [Algebra R O] (z : R)
    (hz : ((W.χΓ W.gam : Oˣ) : O) = algebraMap R O z) (hz1 : ((PD.p : ℕ) : R) ∣ z - 1) :
    IsUnit (algebraMap (LetA O n) W.EE W.π₀) ∧
    IsUnit (algebraMap (LetA O n) W.EE (Formalism.MainNotions.LiftingTheory.qp W)) ∧
    (∀ g ∈ W.AΔ, ∃ g' ∈ W.AΔ, W.γA W.gam g - g = W.π₀ * Formalism.MainNotions.LiftingTheory.qp W * g') ∧
    (∃ r ∈ W.AΔ, W.γA W.gam (Formalism.MainNotions.LiftingTheory.qp W) =
      (algebraMap O (LetA O n) (W.χΓ W.gam : O) + Formalism.MainNotions.LiftingTheory.qp W * r) * Formalism.MainNotions.LiftingTheory.qp W) ∧
    (∃ r ∈ W.AΔ, W.γA W.gam (Formalism.MainNotions.LiftingTheory.pk W 1) =
      (1 + W.π₀ * Formalism.MainNotions.LiftingTheory.qp W * r) * Formalism.MainNotions.LiftingTheory.pk W 1) ∧
    (∀ (i : ZMod n) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
      ∃ (o : O) (g' : LetA O n), g' ∈ W.AΔ ∧
        g = algebraMap O (LetA O n) o * letE i + Formalism.MainNotions.LiftingTheory.qp W * g') ∧
    (∀ (i : ZMod n) (o : O) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
      algebraMap O (LetA O n) o * letE i = Formalism.MainNotions.LiftingTheory.qp W * g → o = 0) := by sorry
