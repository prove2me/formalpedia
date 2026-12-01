-- Prove2me | Theorems.hex_df.hex_6b.Thm_StudentTeacher976_Adaptivity_sigma_monotone_uniform_query_aggregation
-- name    : StudentTeacher976.Adaptivity.sigma_monotone_uniform_query_aggregation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:28:03.687903+00:00
-- url     : https://prove2.me/theorems/df6b10b0-79b7-59f4-ad82-2f605b305f2c
-- title:
--   Sigma closure under uniform monotone query aggregation
-- statement:
--   Fix a hierarchy level $i$ and a language $L\in\Sigma_{i+1}^p$. Let one $\mathrm{FP}^{\Sigma_i^p}$ program generate an encoded finite query list
--
--   $$Q(x)=(w_1,\ldots,w_k).$$
--
--   Let another fixed program at that same original oracle level compute an output bit $F(x,a)$ from the input and a bit vector. Assume this aggregation is monotone at the query arity: for every $x$ and vectors $a,b\in\{0,1\}^{|Q(x)|}$,
--
--   $$a\le b\ \text{coordinatewise and}\ F(x,a)=1\quad\Longrightarrow\quad F(x,b)=1.$$
--
--   Write $\chi_L(Q(x))$ for the vector whose $j$th bit says whether the $j$th query belongs to $L$. Then
--
--   $$\{x:F(x,\chi_L(Q(x)))=1\}\in\Sigma_{i+1}^p.$$
--
--   Thus the next Sigma level is closed under any supplied original-level monotone aggregation of an original-level generated polynomial-size query batch. Conjunction and disjunction are special cases; monotonicity is an explicit hypothesis. Queries may repeat and the list may be empty.
--
--   **Formalization Note.** A truth vector is specified by a position-preserving relation between the query list and bits, rather than by assuming a computable membership function for $L$. Programs have global polynomial clocks on all encoded inputs. The aggregation bit is the first output bit, defaulting to false for empty output. No advice or original-level decision algorithm for the resulting language is asserted.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 (uniform polynomial parallel-query batches), §3.1 pp.19–21 (positive witness pooling and checks of parallel candidate tuples), and Definition1.1 p.6 hierarchy witness normal form. Derived hierarchy closure interface generalizing the positive-support certificate argument: a polynomial mask selects queries with positive certificates and a supplied monotone aggregator accepts the mask. This does not assert arbitrary-presentation conversion or lower-level deterministic recognition.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sigma_monotone_uniform_query_aggregation (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x)))
    (F : Word → Word) (hF : InFP i F)
    (hmono : ∀ (x a b : Word),a.length=(Q x).length → b.length=(Q x).length →
      List.Forall₂ (fun u v : Bool => u=true → v=true) a b →
      (F (tup [x,a])).headD false=true → (F (tup [x,b])).headD false=true) :
    {x : Word | ∃ bs : Word,
      List.Forall₂ (fun w b => b=true ↔ w∈L) (Q x) bs ∧
      (F (tup [x,bs])).headD false=true}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
