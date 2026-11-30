-- Prove2me | Theorems.hex_e4.hex_f3.Thm_GL2QFT_Circuits_excOffer_seeds
-- name    : GL2QFT.Circuits.excOffer_seeds
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:40:44.06778+00:00
-- url     : https://prove2.me/theorems/e4f3538e-7015-585a-964d-6c93e25ddc1c
-- title:
--   Prepare five families of binary exceptional offers
-- statement:
--   Prepare the explicit determinant, two Steinberg, principal and cuspidal source channels before orbit filtering. Two fair bits select the representation family. For the last two families a binary Hadamard register selects a rank; Steinberg uses a single extra bit. Each channel applies its two-level coin rotation. The amplitudes only depend on the field order, family, and selected root parity.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B. The five-channel binary sampler and cyclic-displacement parameterization are a construction for preparing the formalized exceptional amplitudes.

import Definitions.hex_86.hex_7c.Def_GL2QFT_Circuits_ExceptionalOffers

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix

theorem GL2QFT.Circuits.excOffer_seeds (b : Bool) :
    ∃ F : Offers.Family, Offers.Implements F ∧ Offers.Unitary F ∧ Offers.PreparesSeeds b F := by sorry
