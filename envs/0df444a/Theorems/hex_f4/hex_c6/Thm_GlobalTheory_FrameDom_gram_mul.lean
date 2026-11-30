-- Prove2me | Theorems.hex_f4.hex_c6.Thm_GlobalTheory_FrameDom_gram_mul
-- name    : GlobalTheory.FrameDom.gram_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:22:03.045437+00:00
-- url     : https://prove2.me/theorems/f4c6d1b5-a002-5254-9336-786f48ecda96
-- title:
--   Frame Dom: gram mul
-- statement:
--   The Frame Dom construction uses the gram mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalIsometryMapsFlagDomainFrames.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalIsometryMapsFlagDomainFrames.lean#L45-L56

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Theorems.hex_34.hex_2b.Thm_Formalism_L2_Pj_gram_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.FrameDom
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FrameDom.gram_mul {r : ℕ} (G G' : Matrix (Fin r) (Fin r) E) (γ : Matrix (Fin r) (Fin r) E)
    (h : ∀ v w, herm G (γ.mulVec v) (γ.mulVec w) = herm G' v w) (τ : E →+* ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) : gram τ G (γ.map τ * M) = gram τ G' M := by sorry
