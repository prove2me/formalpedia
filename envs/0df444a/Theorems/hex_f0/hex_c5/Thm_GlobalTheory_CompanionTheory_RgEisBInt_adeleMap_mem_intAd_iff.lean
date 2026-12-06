-- Prove2me | Theorems.hex_f0.hex_c5.Thm_GlobalTheory_CompanionTheory_RgEisBInt_adeleMap_mem_intAd_iff
-- name    : GlobalTheory.CompanionTheory.RgEisBInt.adeleMap_mem_intAd_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:53:44.506083+00:00
-- url     : https://prove2.me/theorems/f0c563eb-2732-5b64-9d9a-af8ea15d4807
-- title:
--   Rg Eis BInt: adele Map mem int Ad iff
-- statement:
--   The Rg Eis BInt construction uses the adele Map mem int Ad iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdeleMapMemIntAdIff.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdeleMapMemIntAdIff.lean#L25-L44

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_4f.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleMapMemIntAdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing TensorProduct
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisBInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RgEisBInt.adeleMap_mem_intAd_iff (x : 𝔸[F]) : adeleMap F E x ∈ intAd E ↔ x ∈ intAd F := by sorry
