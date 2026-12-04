-- Prove2me | Theorems.hex_e0.hex_69.Thm_GlobalTheory_CoverRead_Test_pinned_unique
-- name    : GlobalTheory.CoverRead.Test.pinned_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:58.752+00:00
-- url     : https://prove2.me/theorems/e06908c5-2a8b-5c6b-a872-4872952e0064
-- title:
--   Test: pinned unique
-- statement:
--   The Test construction uses the pinned unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspSubsetBaseForms.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspSubsetBaseForms.lean#L91-L100

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspSubsetBaseForms
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverRead GlobalTheory.CoverRead.Test
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
variable {D : D7} {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}

theorem GlobalTheory.CoverRead.Test.pinned_unique (C : Cover T j σ) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (h : C.IsPinned a n)
    (cc : C.U₂.Comp → ℂ) (h' : (withC C cc).IsPinned a n) {f : T.R j} (hf : f ∈ sec (T.Q.Xo j) T.Q.c a n)
    {f₂ : Rul C.d.Xo₂ C.d.c₂} (hf₂ : f₂ ∈ sec C.d.Xo₂ C.d.c₂ a n) (hp : C.IsPull f f₂) {g : GA D (T.V j σ)}
    (hg : T.phiJ j σ a f g ≠ 0) : cc (C.dict₂ g).1 = C.cc₂ (C.dict₂ g).1 := by sorry
