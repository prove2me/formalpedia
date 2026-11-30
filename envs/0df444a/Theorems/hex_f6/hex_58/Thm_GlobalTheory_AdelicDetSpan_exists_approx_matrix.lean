-- Prove2me | Theorems.hex_f6.hex_58.Thm_GlobalTheory_AdelicDetSpan_exists_approx_matrix
-- name    : GlobalTheory.AdelicDetSpan.exists_approx_matrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:49.349186+00:00
-- url     : https://prove2.me/theorems/f65817fd-00b2-51ad-a7a1-fe6981740036
-- title:
--   Adelic Det Span: exists approx matrix
-- statement:
--   The Adelic Det Span construction uses the exists approx matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanDetSetIffAdelicLatticeValuation.lean#L75-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanDetSetIffAdelicLatticeValuation.lean#L75-L111

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdelicDetSpan
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.AdelicDetSpan.exists_approx_matrix (Q : HeightOneSpectrum (𝓞 E)) {n : ℕ}
    (g h : Matrix (Fin n) (Fin n) (Q.adicCompletion E)) (hg : h * g = 1) :
    ∃ X : Matrix (Fin n) (Fin n) E,
      (∀ i j, Valued.v ((h * (algebraMap E (Q.adicCompletion E)).mapMatrix X) i j) ≤ 1) ∧
      Valued.v (h * (algebraMap E (Q.adicCompletion E)).mapMatrix X).det = 1 := by sorry
