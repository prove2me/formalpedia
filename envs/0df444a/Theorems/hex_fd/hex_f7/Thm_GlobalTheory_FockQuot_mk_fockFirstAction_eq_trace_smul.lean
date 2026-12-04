-- Prove2me | Theorems.hex_fd.hex_f7.Thm_GlobalTheory_FockQuot_mk_fockFirstAction_eq_trace_smul
-- name    : GlobalTheory.FockQuot.mk_fockFirstAction_eq_trace_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:31:35.978581+00:00
-- url     : https://prove2.me/theorems/fdf72a5e-4cbf-52f4-962b-db7df83d430c
-- title:
--   Fock Quot: mk fock First Action eq trace smul
-- statement:
--   The Fock Quot construction uses the mk fock First Action eq trace smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNontrivialLiftModule.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNontrivialLiftModule.lean#L105-L109

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.FockQuot
variable (P Q R S : ℕ)

theorem GlobalTheory.FockQuot.mk_fockFirstAction_eq_trace_smul (x : ℚ) (X : Mat P Q) (f : Pol P Q R S) :
    (Submodule.Quotient.mk (fockAct1 P Q R S X f) : Pol P Q R S ⧸ rel P Q R S x) =
      ((x : ℂ) * X.trace) • Submodule.Quotient.mk f := by sorry
