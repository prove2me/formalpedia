-- Prove2me | Theorems.hex_ee.hex_6e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_key_id
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.Tools.key_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:17:41.471955+00:00
-- url     : https://prove2.me/theorems/ee6e114d-e61a-52a8-a070-dc5292470477
-- title:
--   Tools: key id
-- statement:
--   The Tools construction uses the key id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L353-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L353-L382

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
open Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.CrystallineLiftingInputs.Tools.key_id {T : LocLat G Qp LL O} (σ J K : ℕ) (e : ℕ → ℕ) (he : ∀ y ∈ Finset.range K, e y ≤ J)
    (w : W.DD T) (cc : ℕ → W.DD T) (r s : ℕ → LetA O n)
    (hrs : ∀ y, ((PD.p : ℕ) : LetA O n) ^ e y * s y = ((PD.p : ℕ) : LetA O n) ^ σ * r y) :
    ((PD.p : ℕ) : LetA O n) ^ J • (((PD.p : ℕ) : O) ^ σ • W.φD T w -
        ∑ y ∈ Finset.range K, s y • W.φD T (cc y)) =
      ((PD.p : ℕ) : LetA O n) ^ σ • W.φD T (((PD.p : ℕ) : LetA O n) ^ J • w -
        ∑ y ∈ Finset.range K, ((PD.p : ℕ) : LetA O n) ^ (J - e y) • (W.π₀ ^ y • cc y)) +
      ∑ y ∈ Finset.range K, ((PD.p : ℕ) : LetA O n) ^ (σ + (J - e y)) •
        ((W.φA W.π₀ ^ y - r y) • W.φD T (cc y)) := by sorry
