-- Prove2me | Theorems.hex_f7.hex_71.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_qpow___mem_039f414a7857
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_qpow___mem_039f414a7857
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:09.021989+00:00
-- url     : https://prove2.me/theorems/f7719c4e-609c-535c-ac5b-f77d8da39b0d
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs Tools qpow   mem 039f414a7857: P2 M Formalism Main Notions Crystalline Lifting Inputs Tools qpow   mem 039f414a7857
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs Tools qpow   mem 039f414a7857 construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs Tools qpow   mem 039f414a7857 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalClauseOfFrobeniusHyps.lean#L189-L197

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
open Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice Formalism.MainNotions.WachCoordinates.Br

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_qpow___mem_039f414a7857 (hs : W.s = 1) (hR : RingA W) {T : LocLat G Qp LL O} {H : ℕ} {hi : ZMod n → ℕ}
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T (fun _ => H) hi) {x : W.DD T} (hx : x ∈ W.N T) :
    Formalism.MainNotions.LiftingTheory.qp W ^ H • W.φD T x ∈ W.N T := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«Tools».«qpow_φ_mem» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_qpow___mem_039f414a7857
