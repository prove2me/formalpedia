-- Prove2me | Theorems.hex_f9.hex_30.Thm_StudentTeacher976_Adaptivity_good_pair_known_witness_recognition
-- name    : StudentTeacher976.Adaptivity.good_pair_known_witness_recognition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T07:35:20.34996+00:00
-- url     : https://prove2.me/theorems/f930dc11-3966-50bf-8a67-27745f94e31f
-- title:
--   A good pair suffices for known-witness recognition
-- statement:
--   Fix a witness presentation $W$, a tuple student $f$ with the published shape at parameters $n,k,q$, and positive $k,q$. Let $(S,x)$ be a good pair in the source's operational sense: $S$ consists of $k-1$ positive $n$-bit words, $x$ is a further positive $n$-bit word, and the actual fixed-teacher run on the ordered tuple $S\cup\{x\}$ never reveals the coordinate of $x$.
--
--   If a dictionary provides the least valid witness for each word in $S$, then the known-witness recognizer accepts within its $k$-step budget:
--
--   $$\operatorname{Recognize}_{W,f,q}(S\cup\{x\},x,\mathrm{dictionary},k)=\mathrm{true}.$$
--
--   The good-pair condition itself implies that the actual teacher trace is shorter than $k$. No additional short-trace or universal-winning premise is required. This is the local completeness property of Algorithm 1's simulation, independently of the separate combinatorial construction that supplies good pairs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 good-pair definition and p21 Algorithm1, simulation with reference-word least witnesses. Derived local completeness: exact omitted-coordinate counting forces the short trace from the good-pair condition itself.

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
set_option autoImplicit false
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceRecognizer

theorem StudentTeacher976.Adaptivity.good_pair_known_witness_recognition {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hs : TupleStudentShape W n k q f) (S : Finset Word) (x : Word)
    (hg : GoodPair W n k q f S x) (wit : Word → Word)
    (hknown : ∀ a ∈ S, leastWitness W a = some (wit a)) :
    recognizes W f q (orderedInput S x) x wit k 0 [] = true := by sorry
