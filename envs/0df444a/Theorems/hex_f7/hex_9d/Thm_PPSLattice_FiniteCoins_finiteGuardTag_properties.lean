-- Prove2me | Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
-- name    : PPSLattice.FiniteCoins.finiteGuardTag_properties
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:57:31.779762+00:00
-- url     : https://prove2.me/theorems/f79d9f7e-3e5f-576f-8622-9b3ef8397f98
-- title:
--   Exact polynomial-time guarded tag sampler with support and bias guarantees
-- statement:
--   The guard-band tag sampler is exactly implementable with polynomially many fair coins, using binary modulus and guard width. For q > 4B + 3, every emitted tag is allowed by the original tag law, and every Boolean test of the finite tag differs in acceptance probability by at most 2^(-λ).
-- source:
--   Construction 4.6 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_0c.hex_2f.Def_PPSLattice_FiniteGuardTag
import Theorems.hex_5b.hex_94.Thm_PPSLattice_FiniteCoins_pmf_acceptance_coins_modulo_le
import Definitions.hex_7f.hex_28.Def_PPSLattice_tgLaw
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem finiteGuardTag_properties :
    PPTSampler (fun a : ℕ × ℕ × ℕ => BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2])
      (fun a => (finiteGuardTag a.2.1 a.2.2 a.1).map (fun z => encBin z.val)) ∧
    ∀ q B lam : ℕ, 4*B+3 < q →
      (finiteGuardTag q B lam).support ⊆ (tgLaw q B).support ∧
      ∀ test : ZMod q → Bool,
        |(((finiteGuardTag q B lam).map test) true).toReal - (((tgLaw q B).map test) true).toReal|
          ≤ (1 : ℝ) / (2^lam : ℕ) := by sorry

end PPSLattice.FiniteCoins
