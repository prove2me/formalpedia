-- Prove2me | Theorems.hex_f5.hex_e9.Thm_UpperTheory_cramer_matrix_block_triangular_factor
-- name    : UpperTheory.cramer_matrix_block_triangular_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:49.775291+00:00
-- url     : https://prove2.me/theorems/f5e94ea5-775a-55cd-977f-0ae5c5b1fb72
-- title:
--   Upper Theory: cramer matrix block triangular factor
-- statement:
--   The Upper Theory construction uses the cramer matrix block triangular factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CramerMatrixBlockTriangularFactor.lean#L43-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CramerMatrixBlockTriangularFactor.lean#L43-L88

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicArithmetic_DivisorFrames_CramerMatrixBlockTriangularFactor
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame

theorem UpperTheory.cramer_matrix_block_triangular_factor :
    ∀ (K : Type) [Field K] (n r : ℕ) (X : Matrix (Fin n) (Fin r) K) (σ : Fin r → Fin n), (∀ k (hk : k ≤ r), lead X σ k hk ≠ 0) → ∃ β : Matrix (Fin r) (Fin r) K, β.BlockTriangular id ∧ cram X σ = X * β ∧ (∀ i : Fin r, β i i * lead X σ ((i : ℕ) + 1) i.2 = lead X σ i i.2.le) ∧ ((cram X σ).submatrix σ id).det = 1 := by sorry
