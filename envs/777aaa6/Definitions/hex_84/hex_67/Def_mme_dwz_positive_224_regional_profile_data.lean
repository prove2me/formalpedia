-- Prove2me | Definitions.hex_84.hex_67.Def_mme_dwz_positive_224_regional_profile_data
-- name    : mme_dwz_positive_224_regional_profile_data
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-09-20T02:34:57.814985+00:00
-- url     : https://prove2.me/theorems/84673691-359c-433c-89db-0165fb679094
-- title:
--   Exact regional and original Z-profile data for the $T_{2,2,4}$ component
-- statement:
--   Exact rational Z-split data for the positive fourth-level constituent $T_{2,2,4}$ of $CW_5^{\otimes 4}$ (released object 158).
--
--   The Z-coordinate of $(2,2,4)$ is $k = 4$, so each coarse Z-block splits its index as $(k_1, 4-k_1)$ and a profile records the frequencies of the left grade $k_1$. The three regional profiles are the coarse-Z marginals of the public recursive witnesses for this consumer, each over denominator $10^{15}$. The regional weights are the released rotation proportions rounded half-up to $10^{15}$ and exactly normalized; they sum to $10^{15}$.
--
--   The parent profile over $10^{30}$ is the exact weighted mixture
--
--   $$\text{count}_{\text{parent}}(a) \;=\; \sum_{r} \text{count}_r(a)\,\cdot\,W_r ,$$
--
--   which is the original profile of the released object, not a canonicalized child profile. The equality is checked by kernel arithmetic in the companion regional-restriction theorem.
-- source:
--   Duan, Wu, and Zhou, Faster Matrix Multiplication via Asymmetric Hashing, arXiv:2210.10173v5, Definition 3.9 (printed pp. 23-24) and Section 7, Claim 7.1. Released data power4_dup_2.371919.mat (SHA256 2aa5713eb352bc94c939d340743c4107b42d274c9fa2058ff879cd7603142aeb), object 158, rationalized by round-half-up to denominator 10^15 then exact normalization, with regional profiles the coarse-Z marginals of the public recursive witnesses in mme_dwz_fourth_rational_recursive_entropy_data.

import Definitions.hex_11.hex_90.Def_mme_dwz_prescribed_z_split_value
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MME.DWZRestrictedValue BigOperators
set_option autoImplicit false
set_option warningAsError true

namespace MME.DWZPositiveComponent224

/-- Original object-158 parent profile of the canonical (2, 2, 4) constituent, not a
canonicalized child profile. It is the exact regional mixture below. -/
def parentProfile : IntegerZSplitProfile 5 where
  denominator := 1000000000000000000000000000000
  denominator_pos := by norm_num
  count := ![15323329413099431755145615, 72025157105844115992386733216, 855919052397413832790945047167, 72025143809587818937469547462, 15323357741132847443526540]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region0 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![15557581803, 73311766913176, 853345363606345, 73311754287622, 15557611054]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region1 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![15190616108, 71305775033011, 857358082338607, 71305761368604, 15190643670]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region2 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![137195030934148, 217404455861028, 291323181336710, 216862548917312, 137214782950802]
  count_sum := by norm_num [Fin.sum_univ_succ]

def regionalProfile : Fin 3 → IntegerZSplitProfile 5 := ![region0, region1, region2]

/-- Released object-158 rotation weights, normalized over 10^15. -/
def regionalWeight : Fin 3 → ℕ := ![358616051258041, 641383940624756, 8117203]

end MME.DWZPositiveComponent224


