-- Prove2me | Theorems.hex_ff.hex_c0.Thm_GlobalTheory_Glob_JetChainLin_prod_pow_eq
-- name    : GlobalTheory.Glob.JetChainLin.prod_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:58:36.629331+00:00
-- url     : https://prove2.me/theorems/ffc0f3fb-6224-523d-a8bf-d7b4d012a400
-- title:
--   Jet Chain Lin: prod pow eq
-- statement:
--   The Jet Chain Lin construction uses the prod pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L12-L21

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivAt0CompMem
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubst
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open scoped ContDiff
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.JetChainLin
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.Glob.JetChainLin.prod_pow_eq {σ M : Type} [CommMonoid M] (F : σ → M) (e : σ →₀ ℕ) {n : ℕ} (f : Fin n → σ)
    (hm : Finsupp.toMultiset e = (↑(List.ofFn f) : Multiset σ)) :
    (e.prod fun k n => F k ^ n) = ∏ i, F (f i) := by sorry
