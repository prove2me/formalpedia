-- Prove2me | Theorems.hex_ff.hex_24.Thm_MildHamilton_Main_assembly_from_layout
-- name    : MildHamilton.Main.assembly_from_layout
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:05.158693+00:00
-- url     : https://prove2.me/theorems/ff24fa08-f155-5d8a-8f44-ddbd5cd393d9
-- title:
--   Part 2 of Theorem 1.3: a good layout with suitable sizes gives a Hamilton cycle
-- statement:
--   There is an absolute constant $c>0$ such that the following holds. Let $G$ be a $d$-regular graph on $n$ vertices, $0<\delta\le\frac12$, and suppose $V(G)$ has a good layout with block sizes $s,m_R,m_Q,m,h$ and $T$ layers, where $m\ge2$, $h\ge1$, $T\ge1$, $m_R\ge2$. Write $k=m+h$, $D=md/n$, $D_U=m_Rd/n$, $D_C=sd/n$, $L=\log n$, and assume
--   1. $k\le s/(100\log s)$, $D_C\ge134$, $4m_R\le n$ and $(3D+2D_C)L\le c\,\delta^2D_U$;
--   2. $11k\le\delta m_Q$;
--   3. $n\le(T+2)k$ and $2(3k+s+2m_R)\le n$;
--   4. $\dfrac{\delta}{10^4}+\dfrac{3k+s+2m_R}{n}+\dfrac hk\le\dfrac\delta{3100}$ and $2L+2\le\delta D/200$.
--
--   Then $G$ is Hamiltonian.
--
--   This is Part 2 of the proof of Theorem 1.3 (pp. 12-13): a Hamilton router with terminal layers $A=A_0\cup A_1$, $B=B_0\cup B_1$ is built in the reservoir; one terminal is extended by a path of chosen length in the flexible pair so that the number of remaining vertices is divisible by $k$; the leftover vertices are split into small sets $X_i$; Lemma 5.1 gives perfect matchings between consecutive layers $C_i\cup X_i$; Proposition 4.2 closes the Hamilton cycle.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Part 2 of the proof of Theorem 1.3, pp. 12-13

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

namespace MildHamilton.Main

/-- Part 2 of the proof of Theorem 1.3: a `d`-regular graph with a good layout whose block sizes satisfy the
displayed numerical conditions is Hamiltonian (router in the reservoir, flexible path for divisibility,
random split of the leftover, perfect matchings between consecutive layers). -/
theorem assembly_from_layout :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ) (δ : ℝ) (L : Layout V) (s mR mQ m h T : ℕ),
      G.IsRegularOfDegree d → 0 < δ → δ ≤ 1 / 2 → L.IsGood G d δ s mR mQ m h T →
      2 ≤ m → 1 ≤ h → 1 ≤ T → 2 ≤ mR →
      ((m + h : ℕ) : ℝ) ≤ s / (100 * Real.log s) →
      134 ≤ (s : ℝ) / Fintype.card V * d →
      4 * mR ≤ Fintype.card V →
      (3 * ((m : ℝ) / Fintype.card V * d) + 2 * ((s : ℝ) / Fintype.card V * d)) *
          Real.log (Fintype.card V) ≤ c * δ ^ 2 * ((mR : ℝ) / Fintype.card V * d) →
      11 * ((m + h : ℕ) : ℝ) ≤ δ * mQ →
      Fintype.card V ≤ (T + 2) * (m + h) →
      2 * (3 * (m + h) + s + 2 * mR) ≤ Fintype.card V →
      δ / 10000 + ((3 * (m + h) + s + 2 * mR : ℕ) : ℝ) / Fintype.card V + (h : ℝ) / (m + h) ≤ δ / 3100 →
      2 * Real.log (Fintype.card V) + 2 ≤ δ * ((m : ℝ) / Fintype.card V * d) / 200 →
      G.IsHamiltonian := by sorry

end MildHamilton.Main
