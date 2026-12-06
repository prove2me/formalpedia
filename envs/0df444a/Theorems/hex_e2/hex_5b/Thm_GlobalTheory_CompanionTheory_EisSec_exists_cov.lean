-- Prove2me | Theorems.hex_e2.hex_5b.Thm_GlobalTheory_CompanionTheory_EisSec_exists_cov
-- name    : GlobalTheory.CompanionTheory.EisSec.exists_cov
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:24:37.851471+00:00
-- url     : https://prove2.me/theorems/e25b9b00-c460-5423-bc46-1d6352539469
-- title:
--   Eis Sec: exists cov
-- statement:
--   The Eis Sec construction uses the exists cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L197-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L197-L221

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}

theorem GlobalTheory.CompanionTheory.EisSec.exists_cov (hg : A.Good) (hb : Base A ε ν r δ α ω) {i : ι} (hi : ∀ x, x = i) (p : A.uQ ε (Set.univ : Set ι)) :
    ∃ c : cover A ν ι, ((c.1.1 : Rˣ) : R) = pm p (.inr i) (.inr i) ∧ (((c.1.1)⁻¹ : Rˣ) : R) = qm p (.inr i) (.inr i) ∧
      ((c.1.2 : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri (r (xs p i)) (r (ys p i δ)) ∧
      (((c.1.2)⁻¹ : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri (r (xs' p i)) (r (ys' p i δ)) := by sorry
