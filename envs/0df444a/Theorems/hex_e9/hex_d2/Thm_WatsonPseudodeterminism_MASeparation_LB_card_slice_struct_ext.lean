-- Prove2me | Theorems.hex_e9.hex_d2.Thm_WatsonPseudodeterminism_MASeparation_LB_card_slice_struct_ext
-- name    : WatsonPseudodeterminism.MASeparation.LB.card_slice_struct_ext
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:37.547132+00:00
-- url     : https://prove2.me/theorems/e9d2751c-f9bc-5b8d-8aff-2634df2cfed3
-- title:
--   Fixing blocks shrinks the structured slice by $2^{(2h-2)\Delta w}$
-- statement:
--   Let $h\ge1$, let $s\subseteq s'$ be structures ($s'$ extends $s$) and let $z\in\{0,1\}^m$ agree with $c'$. Writing $w,w'$ for their widths,
--   $$2^{(2h-2)(w'-w)}\,|S^{a',b'}_z|\ \le\ |S^{a,b}_z|.$$
--   Indeed $|S^{a,b}_z|=\prod_{i\ \text{free in}\ s}|g^{-1}(z_i)|$, and every block fixed by $s'$ but free in $s$ contributes a factor $|g^{-1}(z_i)|\ge 2^{2h-2}$.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §2.2 (p. 7), where $|S_1|=(1-2^{-h})|S|/2$

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- Fixing Δw more blocks (consistently with z) shrinks the structured slice by a factor
of at least (2^{2h-2})^{Δw}, since |g^{-1}(b)| ≥ 2^{2h-2} for h ≥ 1. -/
theorem card_slice_struct_ext (h m : ℕ) (hh : 1 ≤ h) (s s' : GadgetStructure h m)
    (hext : Extends s s') (z : Fin m → Bool) (hz : s'.Agrees z) :
    (2 : ℝ) ^ ((2 * (h : ℝ) - 2) * ((s'.width : ℝ) - s.width)) * ((slice s'.rectangle z).card : ℝ) ≤
      ((slice s.rectangle z).card : ℝ) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
