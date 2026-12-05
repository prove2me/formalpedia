-- Prove2me | Theorems.hex_ea.hex_94.Thm_WeilConjectures_Etale_exists_isFinite_pullback_away
-- name    : WeilConjectures.Etale.exists_isFinite_pullback_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:24.734089+00:00
-- url     : https://prove2.me/theorems/ea944c5d-7aaf-5985-9701-cb455bb17537
-- title:
--   An étale separated quasi-compact morphism is finite over a neighbourhood of a generic point
-- statement:
--   Let $R$ be a noetherian ring, $\mathfrak p$ a minimal prime and $f:U\to\operatorname{Spec}R$ étale, separated and quasi-compact (universe $u$). There is $s\notin\mathfrak p$ such that $U\times_{\operatorname{Spec}R}\operatorname{Spec}R[1/s]\to\operatorname{Spec}R[1/s]$ is finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 72.1 (tag 03S0): partition of $X$ over whose parts an étale $U\to X$ becomes finite, p. 120. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
universe u
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.exists_isFinite_pullback_away {R : CommRingCat.{u}} [IsNoetherianRing R] (p : Ideal R)
    [p.IsPrime] (hp : p ∈ minimalPrimes R) {U : Scheme.{u}} (f : U ⟶ Spec R) [Etale f]
    [IsSeparated f] [QuasiCompact f] :
    ∃ s ∉ p, IsFinite (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))))) := by sorry
