-- Prove2me | Theorems.hex_ef.hex_ba.Thm_GlobalTheory_T_unitary_maximal_compact_local_conj
-- name    : GlobalTheory.T.unitary_maximal_compact_local_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:15:44.758486+00:00
-- url     : https://prove2.me/theorems/efba5843-c4c4-5682-b199-b3f6d365dbdd
-- title:
--   T: unitary maximal compact local conj
-- statement:
--   The T construction uses the unitary maximal compact local conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMaximalCompactLocalConjStatement.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMaximalCompactLocalConjStatement.lean#L6-L17

import Mathlib
import Definitions.hex_7d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConj
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConjStatement
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_maximal_compact_local_conj : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf → GlobalTheory.Published.LanglandsLemmaUnitary →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (t : E →ₐ[F] Fv F v), ∃ B : GL (Fin n) (Fv F v),
    ∀ (K : Subgroup (GAd σ J)), IsMaxCpt σ J K → ∀ (φ : GAd σ J → ℂ), IsAut σ J K φ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) (Fv F v)) V), IsSmooth π →
    ∀ (m : ℕ) (T : Fin m → V →ₗ[ℂ] (GAd σ J → ℂ)) (x : Fin m → V), (∀ j, IsIntertw σ J t B π (T j)) →
      φ = ∑ j, T j (x j) → ∀ S s, GlobalTheory.StdPar.IsCuspExp σ J Xf Yf S K φ s → (∀ k ∈ S, ∀ i ≤ k, i ∈ S) →
      ∀ i ∈ S, i.val + 1 ≤ n ∧ ∀ (hi : i.val + 1 ≤ n) (ϖ : (Fv F v)ˣ) (L : List ℂ),
        (∀ w, polyAt (jac (blockIndex hi) π (blockScalar₂ (Fv F v) n i ϖ)) L w = 0) →
        ∃ c ∈ L, ‖c‖ = nabs (Fv F v) ϖ ^ (s i).re := by sorry
