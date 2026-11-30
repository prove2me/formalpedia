-- Prove2me | Theorems.hex_fa.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_stalkMap_577ce048f7e3
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_stalkMap_577ce048f7e3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:22.233478+00:00
-- url     : https://prove2.me/theorems/fac2b4a2-9a6e-5d0d-b599-c4fcea9a1889
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk stalk Map 577ce048f7e3: P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk stalk Map 577ce048f7e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk stalk Map 577ce048f7e3 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme eval Stalk stalk Map 577ce048f7e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean#L196-L199

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}
variable {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
open GroundTheory.Heights₂.Heights.ProjScheme
variable (X : ProjScheme A N)

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_stalkMap_577ce048f7e3 {p : X.X} (h : IsOver ρ w (X.ι.base p))
    (y : (projectiveSpace A N).presheaf.stalk (X.ι.base p)) :
    X.evalStalk h ((X.ι.stalkMap p).hom y) = evalStalkProj h y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«evalStalk_stalkMap» := P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_stalkMap_577ce048f7e3
