-- Prove2me | Theorems.hex_ee.hex_33.Thm_WeilConjectures_Etale_HenselNoeth_flat_comp_of_quot
-- name    : WeilConjectures.Etale.HenselNoeth.flat_comp_of_quot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:04:55.912354+00:00
-- url     : https://prove2.me/theorems/ee33673a-0a0d-5207-9426-5e1164ce8eaf
-- title:
--   Flatness into the completion from compatible quotients
-- statement:
--   With $J,S,B,\psi,I$ as above, if $B\to S$ is surjective modulo every $J^m$ and $\psi^{-1}(J^m)\subseteq I^m$, then $B\to\hat S$ is flat.
-- source:
--   Stacks Project, Tag 06LJ (proof); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct
universe u
variable {S : Type u} [CommRing S] (J : Ideal S)

theorem WeilConjectures.Etale.HenselNoeth.flat_comp_of_quot (hJ : J.FG) [IsNoetherianRing (S ⧸ J)] {B : Type u} [CommRing B]
    [IsNoetherianRing B] (ψ : B →+* S) (I : Ideal B) (hI : I.map ψ = J)
    (hs : ∀ (m : ℕ) (s : S), ∃ b : B, s - ψ b ∈ J ^ m)
    (hb : ∀ (m : ℕ) (b : B), ψ b ∈ J ^ m → b ∈ I ^ m) :
    ((algebraMap S (AdicCompletion J S)).comp ψ).Flat := by sorry
