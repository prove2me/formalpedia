-- Prove2me | Theorems.hex_fb.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_gind_add_hind
-- name    : WeilConjectures.TraceFormula.Finiteness.gind_add_hind
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:36:24.751394+00:00
-- url     : https://prove2.me/theorems/fb7ba8dd-cced-4933-bb58-4c00ac4bafee
-- title:
--   A cocycle identity for the indices attached to descent along a finite group
-- statement:
--   In the setting of `GroupTorsorDescentAlg` (a $G$-cocycle $E$ for a finite group $G$ and a flat ring map $R\to S$), let $K$ be a field, $\rho_a,\rho_b:S\otimes_R\mathrm{desc}_G(E)\to K$ two ring maps agreeing on $1\otimes\mathrm{desc}_G(E)$, and $\sigma:S\otimes_RS\to K$ with $\sigma(s\otimes1)=\rho_b(s\otimes1)$ and $\sigma(1\otimes s)=\rho_a(s\otimes1)$. Then $\mathrm{gind}_G(\sigma)+\mathrm{hind}_G(\rho_a)=\mathrm{hind}_G(\rho_b)$ in $G$.
-- source:
--   Auxiliary lemma of this formalization (standard descent theory, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg
import Definitions.hex_55.hex_99.Def_WeilConjectures_TraceFormula_GroupTorsorDescentAlg

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.Etale
open WeilConjectures.TraceFormula.Finiteness
open TensorProduct
open WeilConjectures.Etale.Torsor
universe u v
set_option linter.unusedSectionVars false
variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
variable {R S}
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (E : GCocycle R S G)
variable {K : Type*} [Field K]

theorem WeilConjectures.TraceFormula.Finiteness.gind_add_hind [Module.Flat R S] (ρa ρb : S ⊗[R] descG E →+* K) (σ : S ⊗[R] S →+* K)
    (hφ : ∀ c : descG E, ρa (1 ⊗ₜ c) = ρb (1 ⊗ₜ c))
    (hσ₁ : ∀ s : S, σ (s ⊗ₜ 1) = ρb (s ⊗ₜ 1)) (hσ₂ : ∀ s : S, σ (1 ⊗ₜ s) = ρa (s ⊗ₜ 1)) :
    gindG E σ + hindG E ρa = hindG E ρb := by sorry
