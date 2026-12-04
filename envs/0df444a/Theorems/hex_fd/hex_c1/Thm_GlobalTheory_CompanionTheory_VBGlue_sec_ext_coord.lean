-- Prove2me | Theorems.hex_fd.hex_c1.Thm_GlobalTheory_CompanionTheory_VBGlue_sec_ext_coord
-- name    : GlobalTheory.CompanionTheory.VBGlue.sec_ext_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:17.921802+00:00
-- url     : https://prove2.me/theorems/fdc1183a-af30-5635-88ac-86a7e0e8a255
-- title:
--   VBGlue: sec ext coord
-- statement:
--   The VBGlue construction uses the sec ext coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSheafSecPresheaf.lean#L207-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSheafSecPresheaf.lean#L207-L208

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBGlue
variable {X : Scheme.{0}}
variable {ι : Type} {U : ι → X.Opens} {κ : ι → Type} [∀ α, Fintype (κ α)]
  (g : ∀ α β, κ α → κ β → Γ(X, U α ⊓ U β))
variable {g}

theorem GlobalTheory.CompanionTheory.VBGlue.sec_ext_coord (hc : Coc g) {W : X.Opens} (α : ι) (h : W ≤ U α) {s t : secGroup g W}
    (e : coord g α h s = coord g α h t) : s = t := by sorry
