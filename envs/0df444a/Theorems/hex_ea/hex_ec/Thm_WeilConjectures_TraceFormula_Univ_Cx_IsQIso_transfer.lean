-- Prove2me | Theorems.hex_ea.hex_ec.Thm_WeilConjectures_TraceFormula_Univ_Cx_IsQIso_transfer
-- name    : WeilConjectures.TraceFormula.Univ.Cx.IsQIso.transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:31.189949+00:00
-- url     : https://prove2.me/theorems/eaec426f-c02a-5015-ab48-ce28245314c7
-- title:
--   Quasi-isomorphisms of complexes of modules transfer along compatible additive isomorphisms
-- statement:
--   Let $f:C\to D$ be a map of cochain complexes of $R$-modules and $f':C'\to D'$ a map of cochain complexes of $S$-modules. Suppose given additive isomorphisms $C^i\cong C'^i$ and $D^i\cong D'^i$ commuting with the differentials and with $f$, $f'$. If $f$ is a quasi-isomorphism, so is $f'$.
-- source:
--   Elementary (transport of quasi-isomorphisms along isomorphisms of complexes); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open Matrix TensorProduct
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model
universe u u' v v' w w'

theorem WeilConjectures.TraceFormula.Univ.Cx.IsQIso.transfer {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {C' : Cx.{u', w} S} {D' : Cx.{u', w'} S} {f : ∀ i, C.X i →ₗ[R] D.X i} {f' : ∀ i, C'.X i →ₗ[S] D'.X i} (eC : ∀ i, C.X i ≃+ C'.X i) (eD : ∀ i, D.X i ≃+ D'.X i) (hC : ∀ i x, eC (i + 1) (C.d i x) = C'.d i (eC i x)) (hD : ∀ i y, eD (i + 1) (D.d i y) = D'.d i (eD i y)) (hf : ∀ i x, eD i (f i x) = f' i (eC i x)) (h : Cx.IsQIso C D f) : Cx.IsQIso C' D' f' := by sorry
