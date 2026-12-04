-- Prove2me | Theorems.hex_dc.hex_4e.Thm_NodeStableProj_Main_prog_relabel_stage
-- name    : NodeStableProj.Main.prog_relabel_stage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:32.792394+00:00
-- url     : https://prove2.me/theorems/dc4e63ac-09d7-5c36-98e4-3a5327b5b32f
-- title:
--   Release program: after the shuffle, the edge list is relabelled and moved into the projection program input
-- statement:
--   Let `P` contain the preamble blocks (`Parts P`), let all endpoints of `es` occur in `vs`, `n = |vs|`, `m = |es|`, `S = N+2m+5`, `A = S+n+2m`. Suppose the integer memory `I3` is the result of the complete shuffle (`FyInv … n I3` over some memory `I2`), cells `S+n+j` hold the `j`-th endpoint of `es`, cells `S+j` hold `vs_j`, and every cell `z < 4` not of the form `−v−1` (`v ∈ vs`) still holds the input value. Let the pointers satisfy `p19 = S`, `p20 = S+n`, `p21 = A`, `p18 = N`, `p0 = 0`, `p31 = 1` and be zero outside `ptrU`. Starting at position 111 with tape cursor `1+n`, within `7n + 28m + 20` steps the machine reaches position 140 with real registers, real memory and cursor unchanged; pointer 31 is 1, pointers 32, 11, 12, 13, 18 are unchanged, pointers outside `ptrU` are zero; and the new integer memory `I6` satisfies, on all addresses `z < 4+N+2m`: negative cells are 0; cell 0 holds `D`; for `x < N`, cell `4+x` is non-negative and equals `vs_j` whenever `x` is the position `qv t N j` of the `j`-th vertex; and cell `4+N+j` holds the new label `psiT` of the `j`-th endpoint.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap

open MeasureTheory SmaleNinth NodeStableProj.Release
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE
open NodeStableProj.ReleaseProg5

namespace NodeStableProj.Main

theorem prog_relabel_stage {P : Program} {t : ℕ → unitInterval} {M : ℤ → ℝ}
    (hP : Parts P) (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ x ∈ natflat es, x ∈ vs) (n m N : ℕ) (hn : vs.length = n) (hm : es.length = m)
    (S A : ℤ) (hS : S = N + 2 * m + 5) (hA : A = S + n + 2 * m) (I2 I3 : ℤ → ℤ)
    (inv : FyInv t vs N S A I2 n I3) (hnf : (natflat es).length = 2 * m)
    (eI3 : ∀ (j : ℕ) (hj : j < (natflat es).length),
      I3 (S + n + j) = ((natflat es)[j] : ℤ))
    (vS3 : ∀ j (h : j < vs.length), I3 (S + j) = vs[j])
    (unt : ∀ z : ℤ, z < 4 → (∀ v ∈ vs, z ≠ -(v : ℤ) - 1) → I3 z = I0f (inL D vs es) z)
    (R6 : ℕ → ℝ) (Q6 : ℕ → ℤ) (d19 : Q6 19 = S) (d20 : Q6 20 = S + n) (d21 : Q6 21 = A)
    (d18 : Q6 18 = N) (d0 : Q6 0 = 0) (d31 : Q6 31 = 1) (o6 : ∀ r, r ∉ ptrU → Q6 r = 0) :
    To P t ((7 * n + 28 * m + 18) + 1 + 1) (mk 111 R6 Q6 M I3 (1 + n)) (fun st => ∃ Q12 I6,
      st = mk 140 R6 Q12 M I6 (1 + n) ∧ Q12 31 = 1 ∧ Q12 32 = Q6 32 ∧
      (∀ r, r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 18 → Q12 r = Q6 r) ∧
      (∀ r, r ∉ ptrU → Q12 r = 0) ∧
      (∀ z : ℤ, z < 4 + N + 2 * m → (z < 0 → I6 z = 0) ∧ (z = 0 → I6 z = D) ∧
        (∀ x < N, z = 4 + x → 0 ≤ I6 z ∧ (∀ j (h : j < vs.length), x = qv t N j →
          I6 z = vs[j])) ∧
        (∀ j (h : j < (natflat es).length), z = 4 + N + j →
          I6 z = psiT t vs N ((natflat es)[j])))) := by sorry

end NodeStableProj.Main
