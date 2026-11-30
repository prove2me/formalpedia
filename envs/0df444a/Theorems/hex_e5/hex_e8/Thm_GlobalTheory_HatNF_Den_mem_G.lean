-- Prove2me | Theorems.hex_e5.hex_e8.Thm_GlobalTheory_HatNF_Den_mem_G
-- name    : GlobalTheory.HatNF.Den.mem_G
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:00:12.029139+00:00
-- url     : https://prove2.me/theorems/e5e83272-ca78-53c3-8edd-f0c4b28d51a6
-- title:
--   Den: mem G
-- statement:
--   The Den construction uses the mem G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L244-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L244-L246

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_e0.hex_42.Thm_Formalism_FourierDecayAlt_P_Mx6_mem_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
variable {P : M.Par} (d : Q.NFData P A)

theorem GlobalTheory.HatNF.Den.mem_G {X : A} (hX : X ∈ hats d.L) : TL.gI d.L * X ∈ nfSpan d (hats d.L) 0 1 1 := by sorry
