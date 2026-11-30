-- Prove2me | Theorems.hex_dd.hex_bf.Thm_GlobalTheory_HatNF_RaiseFormula_up_ne
-- name    : GlobalTheory.HatNF.RaiseFormula.up_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:01.266643+00:00
-- url     : https://prove2.me/theorems/ddbf1012-957d-5be0-9d61-84caccde5d91
-- title:
--   Raise Formula: up ne
-- statement:
--   The Raise Formula construction uses the up ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProjRaisingProjEqSmul.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProjRaisingProjEqSmul.lean#L25-L31

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProjRaisingProjEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.RaiseFormula
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem GlobalTheory.HatNF.RaiseFormula.up_ne {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) {a b : M.Ty P} (h : M.Up P l a b) : b ≠ a := by sorry
