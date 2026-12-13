-- Prove2me | Theorems.hex_ea.hex_29.Thm_Erdos910_Rudin_Plane_exists_pbox
-- name    : Erdos910.Rudin.Plane.exists_pbox
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:17.880402+00:00
-- url     : https://prove2.me/theorems/ea2989af-63b6-5f1b-a820-36e393d2ad01
-- title:
--   Small boxes with property λ near a point of B (Rudin's P(U))
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. A box has *property λ* (`Lam A B U β`) if it is in $G(S)$ for some separator $S$ of $I$ missing $A$ such that every section in $G(S)$ meets $B$. Assume hypothesis (2) of Lemma 3: every section $W$ meeting $B$ has a strip $X \in G(S)$ for some separator $S$ missing $A$ with every member of $G(S)$ meeting $B$. If $x_0 \in (i, j+1)$, $y_0 \in H_U$ and $\varphi_U(x_0, y_0) \in B$, then for every $\delta > 0$ there is a box $Z = (a', b') \times C'$ with property λ, $C'$ closed and nonempty, $C' \subseteq (y_0 - \delta, y_0 + \delta)$, $a' \in (x_0 - \delta, x_0)$ and $b' \in (x_0, x_0 + \delta)$.
--
--   _Role:_ Rudin's $P(U)$ in the proof of Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean#L315-L503

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.exists_pbox {A B : Set E}
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy₀ : y₀ ∈ heights U)
    (hp : (stage U.k).φ (x₀, y₀) ∈ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Box, Z.Ok U ∧ Lam A B U Z ∧ IsClosed Z.C ∧ Z.C.Nonempty ∧
      Z.C ⊆ Ioo (y₀ - δ) (y₀ + δ) ∧ Z.a ∈ Ioo (x₀ - δ) x₀ ∧ Z.b ∈ Ioo x₀ (x₀ + δ) := by sorry
