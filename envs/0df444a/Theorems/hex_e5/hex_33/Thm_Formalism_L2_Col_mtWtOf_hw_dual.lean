-- Prove2me | Theorems.hex_e5.hex_33.Thm_Formalism_L2_Col_mtWtOf_hw_dual
-- name    : Formalism.L2.Col.mtWtOf_hw_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:31:33.409756+00:00
-- url     : https://prove2.me/theorems/e533a51d-ab8e-534b-92a2-060f50b76dba
-- title:
--   Col: mt Wt Of hw dual
-- statement:
--   The Col construction uses the mt Wt Of hw dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtAdWtIrr.lean#L297-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtAdWtIrr.lean#L297-L302

import Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
import Definitions.hex_54.hex_e3.Def_Formalism_LocalToGlobal_Columns_MtAdWtIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix

theorem Formalism.L2.Col.mtWtOf_hw_dual (h1 : HwFixedEx) (h2 : HwFixedLine) {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
    {ι : Type} [Fintype ι] (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
    (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ')) (lam : ι → DomWeight n) (τ : ι) (a : NG.AlgWt L n)
    (lam0 : Fin n → ℤ) (hd : (mtWtOf h1 h2 emb hinj hcm lam).IsDual a) (hw : a.HWAt (emb τ) lam0) : lam0 = (lam τ).w := by sorry
