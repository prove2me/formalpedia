-- Prove2me | Theorems.hex_ee.hex_8a.Thm_GlobalTheory_T_fg_span_top_of_lattice_compatible_semilinear
-- name    : GlobalTheory.T.fg_span_top_of_lattice_compatible_semilinear
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:31:13.450787+00:00
-- url     : https://prove2.me/theorems/ee8a202e-0d68-5e1d-a132-886ea02b8599
-- title:
--   T: fg span top of lattice compatible semilinear
-- statement:
--   The T construction uses the fg span top of lattice compatible semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FgSpanTopOfLatticeCompatibleSemilinearStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FgSpanTopOfLatticeCompatibleSemilinearStatement.lean#L9-L10

import Mathlib
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FgSpanTopOfLatticeCompatibleSemilinear
import Mathlib
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FgSpanTopOfLatticeCompatibleSemilinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.DIV Formalism.L2.Rows GlobalTheory.AmbCrd
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fg_span_top_of_lattice_compatible_semilinear : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} (σ : K →+* ℂ) {O : Type} [CommRing O] {φO : O →+* ℂ} {W : Type} [AddCommGroup W] [Module ℂ W] (M : Formalism.BasicNotions.Rows.OLat O φO W) (j : (Fin n → K) →ₛₗ[σ] W) (N : Submodule (𝓞 K) (Fin n → K)), (LinearIndependent ℂ fun i => j (Pi.single i 1)) → Formalism.L2.DIV.OLatTie σ M j N → N.FG ∧ Submodule.span K (N : Set (Fin n → K)) = ⊤ := by sorry
