-- Prove2me | Theorems.hex_f0.hex_19.Thm_WeilConjectures_Etale_torsorPoint_injective
-- name    : WeilConjectures.Etale.torsorPoint_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:57.253542+00:00
-- url     : https://prove2.me/theorems/f01955a5-2826-57d4-8400-2b3e09daab5c
-- title:
--   `torsorPoint` is injective
-- statement:
--   For $P$ affine, if `torsorPoint P φ = torsorPoint P ψ` then $\varphi=\psi$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_85.Def_WeilConjectures_Etale_TorsorRingSimplyTransitiveDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra
variable {S : Type} [CommRing S] {M : Type*} [AddCommGroup M]

theorem WeilConjectures.Etale.torsorPoint_injective (P : FEtTorsor (Spec (.of S)) M) [IsAffine P.E] {Ω : Type}
    [CommRing Ω] {φ ψ : Γ(P.E, ⊤) →+* Ω} (h : torsorPoint P φ = torsorPoint P ψ) : φ = ψ := by sorry
