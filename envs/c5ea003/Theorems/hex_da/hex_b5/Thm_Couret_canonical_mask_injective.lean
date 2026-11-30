-- Prove2me | Theorems.hex_da.hex_b5.Thm_Couret_canonical_mask_injective
-- name    : Couret.canonical_mask_injective
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:43:33.649987+00:00
-- url     : https://prove2.me/theorems/dab57e95-a2e6-4185-9a84-7376a123a65f
-- title:
--   Canonical eight-bit masks are determined by their support
-- statement:
--   Write $C=\mathbb Z/2\mathbb Z\times\mathbb Z/4\mathbb Z$, with residue map $\rho$ taking $(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)$ to $1,7,19,13,11,17,29,23$, respectively. For natural masks $a,b<256$, if they represent the same residue-code support, then
--
--   $$\operatorname{supp}(a)=\operatorname{supp}(b)\Longrightarrow a=b.$$
--
--   The upper bounds are essential because the support inspects only the lowest eight bits.
-- source:
--   Alexandre Couret, Certified minimal memory for a divisor-residue presence observable modulo 30, https://zenodo.org/records/23989640; archive Couret_BC_MOD30_Companion_20261105.zip, SHA-256 9bb2678164c63a9e47c192093f5ce9deb1b7b74a1f1c8fecc77f305a408266a2; file source/S5/MaskSemantics.lean, lines 73–90; source file SHA-256 2b99a0c723013ccd7334d8463e5afb270be06050a7f31c47da8e9c55060a5eb7; import module renamed from MaskSemantics to BCS5MaskSemantics to disambiguate source modules; theorem Couret.canonical_mask_injective

import Definitions.hex_40.hex_e9.Def_Couret_BCS5MaskSemantics_646df6f48a3c
import Std
import Definitions.hex_13.hex_fc.Def_Couret_ModularDivisorBridge_2d9305253316

/-!
COU-87 S3. The bit order is the Python order 1,7,11,13,17,19,23,29,
which differs from the lexicographic C2 x C4 order. Natural masks are used
without machine overflow. No finite-state minimality is asserted here.
-/

namespace Couret

theorem canonical_mask_injective (a b : Nat) (ha : a < 256) (hb : b < 256)
    (he : ∀ u : Code30, maskSupport a u ↔ maskSupport b u) : a = b := by sorry




















































end Couret
