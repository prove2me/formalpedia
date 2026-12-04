-- Prove2me | Theorems.hex_fb.hex_64.Thm_GlobalTheory_NonDomVanish_isUnit_det_famU
-- name    : GlobalTheory.NonDomVanish.isUnit_det_famU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:32.915486+00:00
-- url     : https://prove2.me/theorems/fb6488f1-0ced-50f0-80e1-24eb4585d886
-- title:
--   Non Dom Vanish: is Unit det fam U
-- statement:
--   The Non Dom Vanish construction uses the is Unit det fam U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec.lean#L126-L130

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {J : Type} [DecidableEq J] {m : J → ℕ} {S : Type} [CommRing S]

theorem GlobalTheory.NonDomVanish.isUnit_det_famU (τ₀ : J) (M : Matrix (Fin (m τ₀)) (Fin (m τ₀)) S) (hM : IsUnit M.det) (τ : J) :
    IsUnit (famU τ₀ M τ).det := by sorry
