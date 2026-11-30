-- Prove2me | solution 1 for Kourovka.CenterWeight.split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:38:55.283111+00:00
-- url     : https://prove2.me/submissions/2d187336-c057-41f6-95ed-d83fb4645cc1

import Definitions.hex_00.hex_f3.Def_Kourovka_SolvableWeight
import Definitions.hex_0f.hex_46.Def_Kourovka_CentralProducts
import Definitions.hex_c4.hex_74.Def_Kourovka_CenterWeight
import Theorems.hex_12.hex_a0.Thm_Kourovka_CenterWeight_weight_congr
import Theorems.hex_a7.hex_8e.Thm_Kourovka_AbelianWeight_weight_add_le
import Theorems.hex_91.hex_a2.Thm_Kourovka_AbelianWeight_weight_congr
import Theorems.hex_54.hex_83.Thm_Kourovka_SolvableWeight_weight_add_le
import Theorems.hex_af.hex_69.Thm_Kourovka_SolvableWeight_weight_congr


set_option autoImplicit true
open Kourovka
open Kourovka.CenterWeight
variable {G H : Type*} [Group G] [Group H]
namespace Kourovka.CenterWeight
theorem _root_.solution (P Q : Subgroup G) [Group.FG P] [Group.FG Q]
    (hc : ∀ p : P, ∀ q : Q, Commute (p : G) (q : G))
    (hcover : ∀ g : G, ∃ p : P, ∃ q : Q, (p : G) * q = g) :
    weight P + weight Q ≤ weight G := by
  have h := SolvableWeight.weight_add_le (P ⧸ Subgroup.center P) (Q ⧸ Subgroup.center Q)
  rw [SolvableWeight.weight_congr _ _ (CentralProducts.quotientEquiv P Q hc hcover)] at h
  exact h
end Kourovka.CenterWeight
