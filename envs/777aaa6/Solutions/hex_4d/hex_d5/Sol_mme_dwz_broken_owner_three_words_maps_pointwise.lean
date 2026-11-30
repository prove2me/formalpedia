-- Prove2me | solution 1 for mme_dwz_broken_owner_three_words_maps_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-28T11:00:52.737832+00:00
-- url     : https://prove2.me/submissions/aee356f9-943f-49fe-8a16-06644886a190

import Definitions.hex_04.hex_61.Def_mme_dwz_broken_owner_three_words_data

open MME Module
open MME.DWZSourceAligned

universe u

set_option autoImplicit false
set_option warningAsError true

theorem solution
    {K : Type u} [Field K]
    (m : ℕ) {N : ℕ} (outer : Fin N → Fin 15)
    (copy : DWZSquare.BrokenBlockCopy
      (DWZTable2StandardForm.UsefulBlock m outer))
    (x : AddressModeWord outer 0)
    (y : AddressModeWord outer 1)
    (z : AddressZWord outer) (i : Fin 3) :
    brokenOwnerThreeWordsWordMap K m outer copy x y z i =
      brokenOwnerThreeWordsSelectedMap K m outer copy x y z i := by
  fin_cases i <;> rfl
