-- Prove2me | Theorems.hex_f9.hex_29.Thm_PPADSIS_SubexpSIS_lemma_3_9_sized
-- name    : PPADSIS.SubexpSIS.lemma_3_9_sized
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:08:41.669277+00:00
-- url     : https://prove2.me/theorems/f929a9dd-8811-5ee7-869e-c743a0cfedc7
-- title:
--   Lemma 3.9 — exhaustive search as a polynomial-size regular tree circuit, computed in time polynomial in $|\varphi|$
-- statement:
--   There is a polynomial-time algorithm that, given a Boolean circuit $\varphi:\{0,1\}^n\to\{0,1\}$, outputs a regular tree circuit $C_\varphi$ with address length $p=n$ and
--   $$|C_\varphi|\le\mathrm{poly}(|\varphi|),$$
--   whose output is $(1,a^*)$ for the lexicographically first $a^*\in\{0,1\}^n$ with $\varphi(a^*)=1$, and $(0,0^n)$ if $\varphi$ is unsatisfiable. Here $|\varphi|$ counts the input wires of $\varphi$ as well as its gates (Definition 3.8).
--
--   Formally: there are a map $\Phi$ from circuits to regular tree circuits and an exponent $k$ such that
--
--   - one polynomial-time machine maps the word $1^n\,0\,\langle\varphi\rangle$ to the description of $\Phi(\varphi)$, for every circuit $\varphi$, where $n$ is the number of input wires of $\varphi$ and $\langle\varphi\rangle$ is its description;
--   - for every well-formed circuit $\varphi$ with $n$ inputs and one output, $\Phi(\varphi)$ is a well-formed regular tree circuit with $p=n$, $|\Phi(\varphi)|\le(|\varphi|+2)^k$, and output equal to the exhaustive-search output of $a\mapsto[\varphi(a)=1]$.
--
--   The lemma shows that regular tree circuits, whose description is short even when the tree has exponentially many leaves, can perform exhaustive search; §7.3 uses it to make the SIS puzzle tree-structured.
--
--   Differences from the source:
--   - encoding: "a polynomial-time algorithm, given a Boolean circuit" → a map on circuits computed in polynomial time (`PolyTimeOn`) from the word $1^n\,0\,\langle\varphi\rangle$, defined on every circuit value; reason: the paper fixes no representation and measures $\varphi$ by $|\varphi|\ge n$, whereas the description $\langle\varphi\rangle$ writes $n$ in binary and can have length $O(\log n)$ when most input wires are unused. The unary prefix makes the input length at least $n$, so that the running time is polynomial in $|\varphi|$, as in the paper. With the description alone as input the statement is false: the output has $n$ combining circuits, hence length at least $3n$.
--   - encoding: $|C_\varphi|\le\mathrm{poly}(|\varphi|)$ → $|C_\varphi|\le(|\varphi|+2)^k$ for one $k$; reason: the standard form of a polynomial bound.
--   - encoding: the pair $(s,w)$ → the bit string $s\,w$, and "lexicographically first" → least big-endian value among strings of length $n$; reason: the same order on strings of equal length.
-- source:
--   Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript sha256 17abad73…), p. 22, Lemma 3.9; sizes as in Definition 3.8, p. 22

import Mathlib
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
import Definitions.hex_20.hex_43.Def_PPADSIS_SubexpSIS_RegularTreeCircuit

namespace PPADSIS.SubexpSIS

theorem lemma_3_9_sized :
    ∃ Φ : Circuit → RTC,
      PPSLattice.PolyTimeOn (fun φ : Circuit => unary φ.nIn ++ false :: φ.enc)
        (fun φ => (Φ φ).enc) ∧
      ∃ k : ℕ, ∀ φ : Circuit, φ.WF → φ.outs.length = 1 →
        (Φ φ).WF ∧ (Φ φ).p = φ.nIn ∧ (Φ φ).size ≤ (φ.size + 2) ^ k ∧
        (Φ φ).output = searchOutput φ.nIn (fun a => φ.eval a = [true]) := by sorry

end PPADSIS.SubexpSIS
