-- Prove2me | Theorems.hex_f6.hex_72.Thm_P2M_GlobalTheory_IwaPlace_SdComap_mul_mem_intAE__a0378a9f9ad0
-- name    : P2M_GlobalTheory_IwaPlace_SdComap_mul_mem_intAE__a0378a9f9ad0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:12:29.028787+00:00
-- url     : https://prove2.me/theorems/f6724f71-952d-5c84-b95a-6d43a6028fdf
-- title:
--   P2 M Global Theory Iwa Place Sd Comap mul mem int AE  a0378a9f9ad0: P2 M Global Theory Iwa Place Sd Comap mul mem int AE  a0378a9f9ad0
-- statement:
--   The P2 M Global Theory Iwa Place Sd Comap mul mem int AE  a0378a9f9ad0 construction uses the P2 M Global Theory Iwa Place Sd Comap mul mem int AE  a0378a9f9ad0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L29-L41

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceComapUnitarySupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.SdComap
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem P2M_GlobalTheory_IwaPlace_SdComap_mul_mem_intAE__a0378a9f9ad0 {x y : Af D.host.F ⊗[D.host.F] D.host.E} (hx : x ∈ intAE D) (hy : y ∈ intAE D) :
    x * y ∈ intAE D := by sorry

alias «GlobalTheory».«IwaPlace».«SdComap».«mul_mem_intAE'» := P2M_GlobalTheory_IwaPlace_SdComap_mul_mem_intAE__a0378a9f9ad0
