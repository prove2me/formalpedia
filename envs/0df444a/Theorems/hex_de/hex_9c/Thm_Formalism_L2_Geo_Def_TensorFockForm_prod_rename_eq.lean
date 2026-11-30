-- Prove2me | Theorems.hex_de.hex_9c.Thm_Formalism_L2_Geo_Def_TensorFockForm_prod_rename_eq
-- name    : Formalism.L2.Geo.Def.TensorFockForm.prod_rename_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:18:54.585155+00:00
-- url     : https://prove2.me/theorems/de9c3a7c-06dd-5daf-9b1b-66b0c1f1f01f
-- title:
--   Tensor Fock Form: prod rename eq
-- statement:
--   The Tensor Fock Form construction uses the prod rename eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/TensorFockHolds.lean#L70-L82

import Definitions.hex_46.hex_9d.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_KroneckerProductDet
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def
open Formalism.L2.Geo.Def.TensorFockForm
open Formalism.REAL
variable {T σ : Type} [Fintype T] [DecidableEq T]

theorem Formalism.L2.Geo.Def.TensorFockForm.prod_rename_eq (p : T → MvPolynomial σ ℂ) :
    ∏ τ, rename (Prod.mk τ) (p τ) =
      ∑ g ∈ Fintype.piFinset (fun τ => (p τ).support), monomial (emb g) (∏ τ, coeff (g τ) (p τ)) := by sorry
