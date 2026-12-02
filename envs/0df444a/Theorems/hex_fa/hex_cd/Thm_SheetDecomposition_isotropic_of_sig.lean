-- Prove2me | Theorems.hex_fa.hex_cd.Thm_SheetDecomposition_isotropic_of_sig
-- name    : SheetDecomposition.isotropic_of_sig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:23:18.460068+00:00
-- url     : https://prove2.me/theorems/facd41ee-c11f-576b-b87d-f4148d55ef01
-- title:
--   Sheet Decomposition: isotropic of sig
-- statement:
--   The Sheet Decomposition construction uses the isotropic of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolArith.lean#L42-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolArith.lean#L42-L111

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_99.hex_de.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIndexEq
import Definitions.hex_32.hex_54.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolArith
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem SheetDecomposition.isotropic_of_sig {r p : ℕ} (G : Matrix (Fin r) (Fin r) E) (hG : ∀ a b, cc (G a b) = G b a) (hd : G.det ≠ 0)
    (Ψ : Set (E →+* ℂ)) (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ∨ ComplexEmbedding.conjugate τ ∈ Ψ)
    (hs : ∀ τ ∈ Ψ, ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧
      ReciprocityTheory.ChartRestriction.G.FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ))
    (hr : 3 ≤ r) (h0 : 0 < p) (h1 : p < r) : ∃ e : Fin r → E, e ≠ 0 ∧ herm G e e = 0 := by sorry
