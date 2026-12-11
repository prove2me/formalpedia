-- Prove2me | Theorems.hex_f0.hex_88.Thm_MindUpload_WindowNullspace_exactCommonRollingSumNullspace
-- name    : MindUpload.WindowNullspace.exactCommonRollingSumNullspace
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T20:30:12.474676+00:00
-- url     : https://prove2.me/theorems/f0880e60-44d2-5158-a126-92d84f90cf70
-- title:
--   Exact information loss in two aligned rolling-sum exports
-- statement:
--   A synthetic signal export retains all consecutive rolling sums for two fixed window lengths $m$ and $n$, but not the raw record. The two exports have the same stride of one sample and start alignment, with no gaps or rounded values. To compare two candidate records, let $f(i)$ be their sample difference at index $i\ge0$. Write
--   $$
--   W_k(i)=\sum_{j=0}^{k-1} f(i+j).
--   $$
--   In an additive commutative group, prove that $W_m(i)=W_n(i)=0$ for every start $i$ if and only if the difference satisfies $f(i+d)=f(i)$ for every $i$ and $W_d(0)=0$, where $d=\gcd(m,n)$. Empty sums are zero; physical window lengths are positive, but the statement allows length zero as an algebraic boundary case.
--
--   Thus for coprime lengths there is no invisible difference, whereas a larger greatest common divisor permits a periodic zero-sum component in a real-valued signal. The question probes which information derived signal features can preserve. It models a one-sided sequence with all starts observed, not truncated finite archives, nonoverlapping exports, missing samples, or the stability of numerical inversion.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic

open scoped BigOperators
namespace MindUpload.WindowNullspace

def window {G : Type*} [AddCommGroup G] (f : ℕ → G) (n i : ℕ) : G :=
  ∑ j ∈ Finset.range n, f (i+j)

def vanishes {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ) : Prop :=
  ∀ i : ℕ, window f n i = 0

theorem exactCommonRollingSumNullspace
    {G : Type*} [AddCommGroup G] (f : ℕ → G) (m n : ℕ) :
    (vanishes f m ∧ vanishes f n) ↔
      (∀ i : ℕ, f (i + m.gcd n) = f i) ∧ window f (m.gcd n) 0 = 0 := by sorry

end MindUpload.WindowNullspace
