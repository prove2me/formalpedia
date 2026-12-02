-- Prove2me | Theorems.hex_ec.hex_bf.Thm_AnholcerEtAl2026_two_agents
-- name    : AnholcerEtAl2026.two_agents
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:26:21.994265+00:00
-- url     : https://prove2.me/theorems/ecbf7a0a-4861-5832-88b2-f72daa37813e
-- title:
--   Theorem 3.1: two agents
-- statement:
--   For two agents and $h\in\{0,1\}$: $\delta^h_{ij}=F_j-F_i-c(D^h_j)$, attained by the common chronological ranking; $w$ is universal iff every common ranking gives EFX; $w$ is universal iff $-c(d_A)\le F_B-F_A\le c(d_B)$ (each side only when that agent picks); and $w$ is envy-free for every profile iff $F_A=F_B$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 3.1

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem two_agents (w : List (Fin 2)) :
    (∀ i j : Fin 2, i ≠ j → (turnsOf w j).Nonempty → ∀ h ≤ 1,
      maxDefect w h i j = (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) ∧
      maxDefect w h i j = efhxDefect w (fun _ => Fin.revPerm) h i j) ∧
    (Universal ⊤ w ↔ ∀ π : Equiv.Perm (Fin w.length), ∀ i j : Fin 2, i ≠ j →
      EFXArc w (fun _ => π) i j) ∧
    (Universal ⊤ w ↔
      (∀ hA : (turnsOf w 0).Nonempty, -(cval w ((turnsOf w 0).max' hA) : ℤ) ≤ (F w 1 : ℤ) - F w 0) ∧
      (∀ hB : (turnsOf w 1).Nonempty, (F w 1 : ℤ) - F w 0 ≤ cval w ((turnsOf w 1).max' hB))) ∧
    ((∀ σ : Fin 2 → Equiv.Perm (Fin w.length), ∀ i j : Fin 2, i ≠ j →
      worth σ i (bundle σ (turnFn w) j) ≤ worth σ i (bundle σ (turnFn w) i)) ↔ F w 0 = F w 1) := by sorry

end AnholcerEtAl2026
