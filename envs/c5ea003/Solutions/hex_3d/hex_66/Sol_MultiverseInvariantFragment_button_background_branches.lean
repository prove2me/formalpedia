-- Prove2me | solution 1 for MultiverseInvariantFragment.button_background_branches
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:53:53.920677+00:00
-- url     : https://prove2.me/submissions/f01edc09-b98d-4b05-8a3b-1928590b9398

import Definitions.hex_da.hex_e2.Def_Logic_Multiverse_BooleanValuedRealization

set_option autoImplicit false

open BooleanValuedRealization

theorem solution {Btn Sw : Type*} (S : Finset Btn) (b : Btn) (s : Sw) (hb : b ∈ S) :
    (∃ U : Generic (Set (Gen Sw)), U.mem (cassign S (CAtom.btn b)) ∧
        sat (quot (cassign S) U) (chAtom (Btn := Btn) s)) ∧
    (∃ U : Generic (Set (Gen Sw)), U.mem (cassign S (CAtom.btn b)) ∧
        ¬ sat (quot (cassign S) U) (chAtom (Btn := Btn) s)) := by
  constructor
  · refine ⟨principalGeneric (fun _ : Sw => true), ?_, ?_⟩
    · exact hb
    · rfl
  · refine ⟨principalGeneric (fun _ : Sw => false), ?_, ?_⟩
    · exact hb
    · change ¬ (false = true)
      decide
