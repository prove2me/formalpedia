-- Prove2me | Theorems.hex_fa.hex_41.Thm_mme_dwz_q6_211_normalized_restricted_primary_hash_Ctensor_certificate
-- name    : mme_dwz_q6_211_normalized_restricted_primary_hash_Ctensor_certificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-08-27T12:34:29.75895+00:00
-- url     : https://prove2.me/theorems/fa41415a-3866-47e6-b5bf-7a8d6e19f6bb
-- title:
--   A normalized restricted row-211 power realizes one primary C-tensor family
-- statement:
--   Let n=1036722900000000 m, so the literal row-211 component occurs to power 2n in the DWZ Table-2 allocation. Given an ordinary induced q=6 primary family of address length 2n, the twice-cyclic normalization of the literal Z-restricted row-211 power contains a direct sum of A C-tensor stars, each with H components of common volume 6^(4G+2L). The normalization is the inverse of the exact row-211 router orientation. The row Z-word availability condition becomes precisely the already-balanced mode-Y marginal of the primary family, so no common-halving or paired-induced hypothesis is used.
-- source:
--   Duan--Wu--Zhou, Faster Matrix Multiplication via Asymmetric Hashing, arXiv:2210.10173v5, Section 6.3 and Table 2, row 211; Coppersmith--Winograd (1990), primary C-tensor extraction on pp. 270--272.

import Definitions.hex_68.hex_6c.Def_CTensorOneHOneFamilyCertificate
import Definitions.hex_af.hex_6b.Def_mme_CW_q6_primary_hash_family
import Definitions.hex_96.hex_2c.Def_mme_dwz_component_word_projection
import Definitions.hex_1e.hex_2e.Def_mme_permutation

open MME MME.TensorObj MME.DWZComponentRestriction

universe u

theorem mme_dwz_q6_211_normalized_restricted_primary_hash_Ctensor_certificate
    {K : Type u} [Field K]
    (m L G A H : ℕ)
    (family : CWQ6PrimaryHashFamily
      (1036722900000000 * m) L G A H) :
    Nonempty
      (CTensorOneHOneFamilyCertificate
        (TensorObj.permObj (cyclicPerm.trans cyclicPerm)
          (restrictedComponentPower K (14 : Fin 15) m))
        A H (6 ^ (4 * G + 2 * L))) := by
  sorry
