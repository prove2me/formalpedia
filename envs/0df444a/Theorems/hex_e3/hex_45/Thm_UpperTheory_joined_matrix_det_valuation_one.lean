-- Prove2me | Theorems.hex_e3.hex_45.Thm_UpperTheory_joined_matrix_det_valuation_one
-- name    : UpperTheory.joined_matrix_det_valuation_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:32:28.628603+00:00
-- url     : https://prove2.me/theorems/e3452baa-6573-5f61-a1e6-6e7adefa10e4
-- title:
--   Upper Theory: joined matrix det valuation one
-- statement:
--   The Upper Theory construction uses the joined matrix det valuation one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/JoinedMatrixDetValuationOne.lean#L53-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/JoinedMatrixDetValuationOne.lean#L53-L120

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_4a.hex_b2.Def_Development_AutomorphicArithmetic_DivisorFrames_JoinedMatrixDetValuationOne
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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

theorem UpperTheory.joined_matrix_det_valuation_one :
    ∀ (K : Type) [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ (r s N : ℕ) (h : r + s = N) (M₁ : Matrix (Fin N) (Fin r) K) (M₂ L : Matrix (Fin N) (Fin s) K) (σ : Fin r → Fin N), (∀ k i, w (M₁ k i) ≤ 1) → (∀ k i, w (M₂ k i) ≤ 1) → (∀ k i, w (L k i) ≤ 1) → (M₁.submatrix σ id).det = 1 → M₂ᵀ * L = 1 → (∀ i j, w ((M₁ᵀ * M₂) i j) < 1) → w (joinM h M₁ L).det = 1 := by sorry
