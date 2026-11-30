-- Prove2me | Definitions.hex_84.hex_bb.Def_mme_dwz_positive_422_regional_profile_data
-- name    : mme_dwz_positive_422_regional_profile_data
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-09-20T02:54:04.462803+00:00
-- url     : https://prove2.me/theorems/84bb41da-645c-4060-931a-aab108f64206
-- title:
--   Exact regional and original Z-profile data for the $T_{4,2,2}$ component
-- statement:
--   Exact rational Z-split data for the positive fourth-level constituent $T_{4,2,2}$ of $CW_5^{\otimes 4}$ (released object 171).
--
--   The Z-coordinate of $(4,2,2)$ is $k = 2$, so each coarse Z-block splits its index as $(k_1, 2-k_1)$ and a profile records the frequencies of the left grade $k_1$. The three regional profiles are the coarse-Z marginals of the public recursive witnesses for this consumer, each over denominator $10^{15}$. The regional weights are the released rotation proportions rounded half-up to $10^{15}$ and exactly normalized; they sum to $10^{15}$.
--
--   The parent profile over $10^{30}$ is the exact weighted mixture
--
--   $$\text{count}_{\text{parent}}(a) \;=\; \sum_{r} \text{count}_r(a)\,\cdot\,W_r ,$$
--
--   which is the original profile of the released object, not a canonicalized child profile. The equality is checked by kernel arithmetic in the companion regional-restriction theorem.
-- source:
--   Duan, Wu, and Zhou, Faster Matrix Multiplication via Asymmetric Hashing, arXiv:2210.10173v5, Definition 3.9 (printed pp. 23-24) and Section 7, Claim 7.1. Released data power4_dup_2.371919.mat (SHA256 2aa5713eb352bc94c939d340743c4107b42d274c9fa2058ff879cd7603142aeb), object 171, rationalized by round-half-up to denominator 10^15 then exact normalization, with regional profiles the coarse-Z marginals of the public recursive witnesses in mme_dwz_fourth_rational_recursive_entropy_data.

import Definitions.hex_11.hex_90.Def_mme_dwz_prescribed_z_split_value
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MME.DWZRestrictedValue BigOperators
set_option autoImplicit false
set_option warningAsError true

namespace MME.DWZPositiveComponent422

/-- Original object-171 parent profile of the canonical (4, 2, 2) constituent, not a
canonicalized child profile. It is the exact regional mixture below. -/
def parentProfile : IntegerZSplitProfile 5 where
  denominator := 1000000000000000000000000000000
  denominator_pos := by norm_num
  count := ![181937470768209850518065028448, 636125049900482117747969003170, 181937479331308031733965968382, 0, 0]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region0 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![181156312220927, 637687368707458, 181156319071615, 0, 0]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region1 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![183320068150303, 633359852105440, 183320079744257, 0, 0]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region2 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![340786929987583, 318426139291482, 340786930720935, 0, 0]
  count_sum := by norm_num [Fin.sum_univ_succ]

def regionalProfile : Fin 3 → IntegerZSplitProfile 5 := ![region0, region1, region2]

/-- Released object-171 rotation weights, normalized over 10^15. -/
def regionalWeight : Fin 3 → ℕ := ![638980767041412, 361019226345451, 6613137]

end MME.DWZPositiveComponent422


