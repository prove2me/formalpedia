-- Prove2me | Theorems.hex_f0.hex_48.Thm_GlobalTheory_NL_RightExactKs_compactSpace_sub
-- name    : GlobalTheory.NL.RightExactKs.compactSpace_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:35:07.460635+00:00
-- url     : https://prove2.me/theorems/f048d2c8-0101-5cd4-ba46-9a594d2c0541
-- title:
--   Right Exact Ks: compact Space sub
-- statement:
--   The Right Exact Ks construction uses the compact Space sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemContinuousCocyclesRestrictLattice.lean#L150-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemContinuousCocyclesRestrictLattice.lean#L150-L156

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_cf.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WeakIdealLattices
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_5b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExactStatement
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContinuousCocyclesRestrictLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.RightExactKs
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.NL
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.NL.RightExactKs.compactSpace_sub {K E : FinExt l} (hle : K.1 ≤ E.1) (H : Subgroup ↥(GK K))
    (hH : ∀ x : ↥(GK K), x ∈ H ↔ (x : GQ l) ∈ GK E) : CompactSpace ↥H := by sorry
