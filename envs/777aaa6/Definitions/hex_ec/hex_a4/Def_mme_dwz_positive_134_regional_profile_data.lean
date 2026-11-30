-- Prove2me | Definitions.hex_ec.hex_a4.Def_mme_dwz_positive_134_regional_profile_data
-- name    : mme_dwz_positive_134_regional_profile_data
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-09-20T02:03:18.142464+00:00
-- url     : https://prove2.me/theorems/eca4895a-f787-4924-af5a-7e6f4fdc35ac
-- title:
--   Exact regional and original Z-profile data for the $T_{1,3,4}$ component
-- statement:
--   Exact rational Z-split data for the positive fourth-level constituent $T_{1,3,4}$ of $CW_5^{\otimes 4}$ (released object 151).
--
--   The Z-coordinate of $(1,3,4)$ is $k = 4$, so each coarse Z-block splits its index as $(k_1, 4-k_1)$ and a profile records the frequencies of the left grade $k_1$. The three regional profiles are the coarse-Z marginals of the public recursive witnesses for this consumer, each over denominator $10^{15}$. The regional weights are the released rotation proportions rounded half-up to $10^{15}$ and exactly normalized; they sum to $10^{15}$.
--
--   The parent profile over $10^{30}$ is the exact weighted mixture
--
--   $$\text{count}_{\text{parent}}(a) \;=\; \sum_{r} \text{count}_r(a)\,\cdot\,W_r ,$$
--
--   which is the original profile of the released object, not a canonicalized child profile. The equality is checked by kernel arithmetic in the companion regional-restriction theorem.
-- source:
--   Duan, Wu, and Zhou, Faster Matrix Multiplication via Asymmetric Hashing, arXiv:2210.10173v5, Definition 3.9 (printed pp. 23-24) and Section 7, Claim 7.1. Released data power4_dup_2.371919.mat (SHA256 2aa5713eb352bc94c939d340743c4107b42d274c9fa2058ff879cd7603142aeb), object 151, rationalized by round-half-up to denominator 10^15 then exact normalization, with regional profiles the coarse-Z marginals of the public recursive witnesses in mme_dwz_fourth_rational_recursive_entropy_data.

import Definitions.hex_11.hex_90.Def_mme_dwz_prescribed_z_split_value
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MME.DWZRestrictedValue BigOperators
set_option autoImplicit false
set_option warningAsError true

namespace MME.DWZPositiveComponent134

/-- Original object-151 parent profile of the canonical (1, 3, 4) constituent, not a
canonicalized child profile. It is the exact regional mixture below. -/
def parentProfile : IntegerZSplitProfile 5 where
  denominator := 1000000000000000000000000000000
  denominator_pos := by norm_num
  count := ![15464618093589756823253913, 72089434438510093271636731687, 855790219898924325342553259309, 72089416398130957534313182364, 15464646341034094673572727]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region0 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![15571694343, 73938994293844, 852090886324382, 73938975962918, 15571724513]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region1 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![146504837483570, 236207047680827, 239541427610383, 231292373277374, 146454313947846]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region2 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![15325939250, 69768181980265, 860433001665285, 69768164448634, 15325966566]
  count_sum := by norm_num [Fin.sum_univ_succ]

def regionalProfile : Fin 3 → IntegerZSplitProfile 5 := ![region0, region1, region2]

/-- Released object-151 rotation weights, normalized over 10^15. -/
def regionalWeight : Fin 3 → ℕ := ![556546331884981, 13002624, 443453655112395]

end MME.DWZPositiveComponent134


