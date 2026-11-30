-- Prove2me | Theorems.hex_eb.hex_e7.Thm_GlobalTheory_TamOne_sigR_cj_eq_locConj
-- name    : GlobalTheory.TamOne.sigR_cj_eq_locConj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:17.064341+00:00
-- url     : https://prove2.me/theorems/ebe73ec4-cc6b-59ca-9e08-93b4936f4bbb
-- title:
--   Tam One: sig R cj eq loc Conj
-- statement:
--   The Tam One construction uses the sig R cj eq loc Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalTraceOneElement.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalTraceOneElement.lean#L11-L17

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TamOne.sigR_cj_eq_locConj (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (z : Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E) z = GlobalTheory.SelfDualGenus.locConj v z := by sorry
