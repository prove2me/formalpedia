-- Prove2me | Theorems.hex_fc.hex_d8.Thm_OAI_TreeEdit_BinaryLower_Code_block_pair_charge_of_segment_separation
-- name    : OAI.TreeEdit.BinaryLower.Code.block_pair_charge_of_segment_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:50:40.875151+00:00
-- url     : https://prove2.me/theorems/fcd8ab59-874c-4a09-9f83-dffb19804ae3
-- title:
--   Local charge for a long bad block pair
-- statement:
--   Let $x,y$ be words of length $MP$ over any alphabet, viewed as $M$ blocks of width $P>0$, and let $f,g:\{0,\dots,r-1\}\to\{0,\dots,MP-1\}$ be strictly increasing with $x_{f(t)}=y_{g(t)}$ for all $t$. Label each index by its block pair $\lambda(t)=(\lfloor f(t)/P\rfloor,\lfloor g(t)/P\rfloor)$, with fibres $F(b)$ and spans $\mathrm{Span}_f(b)$, $\mathrm{Span}_g(b)$. Assume block-segment separation at cutoff $a_0$: for each bad pair $(b_1,b_2)$ with $b_1,b_2<M$, all $a\ge a_0$, and all length-$a$ windows inside block $b_1$ of $x$ and block $b_2$ of $y$, every common subsequence $w$ of the two windows has $100|w|\le99a$. If $b$ is a bad pair with $F(b)$ nonempty and $|F(b)|\ge a_0$, then
--   $$
--   |F(b)|\le100\Bigl(\bigl(|\mathrm{Span}_f(b)|-|F(b)|\bigr)+\bigl(|\mathrm{Span}_g(b)|-|F(b)|\bigr)\Bigr).
--   $$
--
--   Every hundred matches inside a long bad block pair force at least one unmatched position in its two spans.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/BinaryEdit/UnequalSegments.lean#L36-L134

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode
import Definitions.hex_82.hex_c3.Def_OAI_Combinatorics_BinaryEdit_CodeAdditive
import Definitions.hex_54.hex_91.Def_OAI_Combinatorics_BinaryEdit_MatchingSpanBudget
import Definitions.hex_78.hex_c2.Def_OAI_Combinatorics_BinaryEdit_MatchingSegments
import Definitions.hex_25.hex_b9.Def_OAI_Combinatorics_BinaryEdit_UnequalSegments

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Code

theorem OAI.TreeEdit.BinaryLower.Code.block_pair_charge_of_segment_separation
    {α : Type*} {r M P : ℕ} (hP : 0 < P)
    (x y : Fin (M * P) → α)
    (f g : Fin r → Fin (M * P)) (hf : StrictMono f) (hg : StrictMono g)
    (hmatch : ∀ t, x (f t) = y (g t))
    (bad : ℕ × ℕ → Prop) (a₀ : ℕ)
    (hsep : BlockSegmentSeparation x y bad a₀)
    (b : ℕ × ℕ) (hb : bad b)
    (hvisit : ∃ t, ((f t).val / P, (g t).val / P) = b)
    (hlarge : a₀ ≤
      (Finset.univ.filter (fun t => ((f t).val / P, (g t).val / P) = b)).card) :
    (Finset.univ.filter (fun t => ((f t).val / P, (g t).val / P) = b)).card ≤
      100 * (((matchingSpan f (fun t => ((f t).val / P, (g t).val / P)) b).card -
        (Finset.univ.filter (fun t => ((f t).val / P, (g t).val / P) = b)).card) +
        ((matchingSpan g (fun t => ((f t).val / P, (g t).val / P)) b).card -
        (Finset.univ.filter (fun t => ((f t).val / P, (g t).val / P) = b)).card)) := by sorry
