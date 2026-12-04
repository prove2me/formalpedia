-- Prove2me | Theorems.hex_ec.hex_6d.Thm_GlobalTheory_FrameSign_im_hermForm_signed
-- name    : GlobalTheory.FrameSign.im_hermForm_signed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:46:14.071188+00:00
-- url     : https://prove2.me/theorems/ec6d023a-b594-552b-afa7-5fbf8592e61a
-- title:
--   Frame Sign: im herm Form signed
-- statement:
--   The Frame Sign construction uses the im herm Form signed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ImNegOfFramePeriodVector.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ImNegOfFramePeriodVector.lean#L35-L53

import Mathlib
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RigFrame
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TriangularFrameMovesPeriodBlockTriangular
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.FrameSign

theorem GlobalTheory.FrameSign.im_hermForm_signed {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (q : ℕ) (ξ : E)
    (Gm : Matrix (Fin r) (Fin r) E) (Ψ : Finset (E →+* ℂ))
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) (idx : Fin g ≃ Ψ × Fin r)
    (hξ : cc ξ = -ξ) (x : Frame Ψ r)
    (hx : ∀ τ : Ψ, gram τ.1 Gm (mat x τ) = Matrix.diagonal fun a : Fin r => ((sgn q (a : ℕ) : ℝ) : ℂ))
    (P : (Fin r → E) → Fin g → ℂ)
    (hP : ∀ v k, P v k = if ((idx k).2 : ℕ) < q then
      hermC (idx k).1.1 Gm (col (mat x (idx k).1) (idx k).2) (Data.emb (idx k).1.1 v)
      else ((mat x (idx k).1)⁻¹ *ᵥ Data.emb (idx k).1.1 v) (idx k).2) (v w : Fin r → E) :
    (hermForm (Matrix.diagonal fun k => ((2 * ((idx k).1.1 ξ).im : ℝ) : ℂ)) (P v) (P w)).im =
      ((Algebra.trace ℚ E (ξ * herm Gm v w) : ℚ) : ℝ) := by sorry
