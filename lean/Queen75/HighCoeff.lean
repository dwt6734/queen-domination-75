import Queen75.Weighted

/-!
# Interpolation equations of orders three and four

The variables x,X are the second and fourth column power sums.
The four row sums are a,A,y,Y and the four common label sums
are c,C,l,L, in increasing order of degree. The odd column sums
are zero. The integer coefficients are checked against the signed
binomial convolution in Unpaired.coeff.
-/
namespace Queen75.ZI
open Queen75.Unpaired Queen75.Even
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
theorem k15_19_16 : coeff 15 19 16 = -27170 := by decide +kernel
theorem k15_19_18 : coeff 15 19 18 = 27170 := by decide +kernel
theorem k16_18_16 : coeff 16 18 16 = 1430 := by decide +kernel
theorem k16_18_18 : coeff 16 18 18 = 1430 := by decide +kernel
theorem k16_19_16 : coeff 16 19 16 = -21450 := by decide +kernel
theorem k16_19_17 : coeff 16 19 17 = 27170 := by decide +kernel
theorem k16_19_18 : coeff 16 19 18 = 27170 := by decide +kernel
theorem k16_19_19 : coeff 16 19 19 = -21450 := by decide +kernel
theorem k17_17_16 : coeff 17 17 16 = 24310 := by decide +kernel
theorem k17_17_18 : coeff 17 17 18 = -24310 := by decide +kernel
theorem k17_18_16 : coeff 17 18 16 = 24310 := by decide +kernel
theorem k17_18_17 : coeff 17 18 17 = 24310 := by decide +kernel
theorem k17_18_18 : coeff 17 18 18 = -24310 := by decide +kernel
theorem k17_18_19 : coeff 17 18 19 = -24310 := by decide +kernel
theorem k17_19_16 : coeff 17 19 16 = 4862 := by decide +kernel
theorem k17_19_17 : coeff 17 19 17 = 48620 := by decide +kernel
theorem k17_19_18 : coeff 17 19 18 = 0 := by decide +kernel
theorem k17_19_19 : coeff 17 19 19 = -48620 := by decide +kernel
theorem k17_19_20 : coeff 17 19 20 = -4862 := by decide +kernel
theorem k18_16_16 : coeff 18 16 16 = 1430 := by decide +kernel
theorem k18_16_18 : coeff 18 16 18 = 1430 := by decide +kernel
theorem k18_17_16 : coeff 18 17 16 = 24310 := by decide +kernel
theorem k18_17_17 : coeff 18 17 17 = -24310 := by decide +kernel
theorem k18_17_18 : coeff 18 17 18 = -24310 := by decide +kernel
theorem k18_17_19 : coeff 18 17 19 = 24310 := by decide +kernel
theorem k18_18_16 : coeff 18 18 16 = 43758 := by decide +kernel
theorem k18_18_17 : coeff 18 18 17 = 0 := by decide +kernel
theorem k18_18_18 : coeff 18 18 18 = -48620 := by decide +kernel
theorem k18_18_19 : coeff 18 18 19 = 0 := by decide +kernel
theorem k18_18_20 : coeff 18 18 20 = 43758 := by decide +kernel
theorem k18_19_16 : coeff 18 19 16 = 43758 := by decide +kernel
theorem k18_19_17 : coeff 18 19 17 = 43758 := by decide +kernel
theorem k18_19_18 : coeff 18 19 18 = -48620 := by decide +kernel
theorem k18_19_19 : coeff 18 19 19 = -48620 := by decide +kernel
theorem k18_19_20 : coeff 18 19 20 = 43758 := by decide +kernel
theorem k18_19_21 : coeff 18 19 21 = 43758 := by decide +kernel
theorem k19_15_16 : coeff 19 15 16 = -27170 := by decide +kernel
theorem k19_15_18 : coeff 19 15 18 = 27170 := by decide +kernel
theorem k19_16_16 : coeff 19 16 16 = -21450 := by decide +kernel
theorem k19_16_17 : coeff 19 16 17 = -27170 := by decide +kernel
theorem k19_16_18 : coeff 19 16 18 = 27170 := by decide +kernel
theorem k19_16_19 : coeff 19 16 19 = 21450 := by decide +kernel
theorem k19_17_16 : coeff 19 17 16 = 4862 := by decide +kernel
theorem k19_17_17 : coeff 19 17 17 = -48620 := by decide +kernel
theorem k19_17_18 : coeff 19 17 18 = 0 := by decide +kernel
theorem k19_17_19 : coeff 19 17 19 = 48620 := by decide +kernel
theorem k19_17_20 : coeff 19 17 20 = -4862 := by decide +kernel
theorem k19_18_16 : coeff 19 18 16 = 43758 := by decide +kernel
theorem k19_18_17 : coeff 19 18 17 = -43758 := by decide +kernel
theorem k19_18_18 : coeff 19 18 18 = -48620 := by decide +kernel
theorem k19_18_19 : coeff 19 18 19 = 48620 := by decide +kernel
theorem k19_18_20 : coeff 19 18 20 = 43758 := by decide +kernel
theorem k19_18_21 : coeff 19 18 21 = -43758 := by decide +kernel
theorem k19_19_16 : coeff 19 19 16 = 75582 := by decide +kernel
theorem k19_19_17 : coeff 19 19 17 = 0 := by decide +kernel
theorem k19_19_18 : coeff 19 19 18 = -92378 := by decide +kernel
theorem k19_19_19 : coeff 19 19 19 = 0 := by decide +kernel
theorem k19_19_20 : coeff 19 19 20 = 92378 := by decide +kernel
theorem k19_19_21 : coeff 19 19 21 = 0 := by decide +kernel
theorem k19_19_22 : coeff 19 19 22 = -75582 := by decide +kernel
theorem k34_38_36 : coeff 34 38 36 = -9593714460 := by decide +kernel
theorem k34_38_38 : coeff 34 38 38 = 9034194840 := by decide +kernel
theorem k35_37_36 : coeff 35 37 36 = 0 := by decide +kernel
theorem k35_37_38 : coeff 35 37 38 = 477638700 := by decide +kernel
theorem k35_38_36 : coeff 35 38 36 = -9075135300 := by decide +kernel
theorem k35_38_37 : coeff 35 38 37 = 9075135300 := by decide +kernel
theorem k35_38_38 : coeff 35 38 38 = 9552774000 := by decide +kernel
theorem k35_38_39 : coeff 35 38 39 = -7642219200 := by decide +kernel
theorem k36_36_36 : coeff 36 36 36 = 9075135300 := by decide +kernel
theorem k36_36_38 : coeff 36 36 38 = -8597496600 := by decide +kernel
theorem k36_37_36 : coeff 36 37 36 = 9075135300 := by decide +kernel
theorem k36_37_37 : coeff 36 37 37 = 9075135300 := by decide +kernel
theorem k36_37_38 : coeff 36 37 38 = -8597496600 := by decide +kernel
theorem k36_37_39 : coeff 36 37 39 = -8597496600 := by decide +kernel
theorem k36_38_36 : coeff 36 38 36 = 477638700 := by decide +kernel
theorem k36_38_37 : coeff 36 38 37 = 18150270600 := by decide +kernel
theorem k36_38_38 : coeff 36 38 38 = 477638700 := by decide +kernel
theorem k36_38_39 : coeff 36 38 39 = -17194993200 := by decide +kernel
theorem k36_38_40 : coeff 36 38 40 = -1289624490 := by decide +kernel
theorem k37_35_36 : coeff 37 35 36 = 0 := by decide +kernel
theorem k37_35_38 : coeff 37 35 38 = 477638700 := by decide +kernel
theorem k37_36_36 : coeff 37 36 36 = 9075135300 := by decide +kernel
theorem k37_36_37 : coeff 37 36 37 = -9075135300 := by decide +kernel
theorem k37_36_38 : coeff 37 36 38 = -8597496600 := by decide +kernel
theorem k37_36_39 : coeff 37 36 39 = 8597496600 := by decide +kernel
theorem k37_37_36 : coeff 37 37 36 = 17672631900 := by decide +kernel
theorem k37_37_37 : coeff 37 37 37 = 0 := by decide +kernel
theorem k37_37_38 : coeff 37 37 38 = -17672631900 := by decide +kernel
theorem k37_37_39 : coeff 37 37 39 = 0 := by decide +kernel
theorem k37_37_40 : coeff 37 37 40 = 15905368710 := by decide +kernel
theorem k37_38_36 : coeff 37 38 36 = 17672631900 := by decide +kernel
theorem k37_38_37 : coeff 37 38 37 = 17672631900 := by decide +kernel
theorem k37_38_38 : coeff 37 38 38 = -17672631900 := by decide +kernel
theorem k37_38_39 : coeff 37 38 39 = -17672631900 := by decide +kernel
theorem k37_38_40 : coeff 37 38 40 = 15905368710 := by decide +kernel
theorem k37_38_41 : coeff 37 38 41 = 15905368710 := by decide +kernel
theorem k38_34_36 : coeff 38 34 36 = -9593714460 := by decide +kernel
theorem k38_34_38 : coeff 38 34 38 = 9034194840 := by decide +kernel
theorem k38_35_36 : coeff 38 35 36 = -9075135300 := by decide +kernel
theorem k38_35_37 : coeff 38 35 37 = -9075135300 := by decide +kernel
theorem k38_35_38 : coeff 38 35 38 = 9552774000 := by decide +kernel
theorem k38_35_39 : coeff 38 35 39 = 7642219200 := by decide +kernel
theorem k38_36_36 : coeff 38 36 36 = 477638700 := by decide +kernel
theorem k38_36_37 : coeff 38 36 37 = -18150270600 := by decide +kernel
theorem k38_36_38 : coeff 38 36 38 = 477638700 := by decide +kernel
theorem k38_36_39 : coeff 38 36 39 = 17194993200 := by decide +kernel
theorem k38_36_40 : coeff 38 36 40 = -1289624490 := by decide +kernel
theorem k38_37_36 : coeff 38 37 36 = 17672631900 := by decide +kernel
theorem k38_37_37 : coeff 38 37 37 = -17672631900 := by decide +kernel
theorem k38_37_38 : coeff 38 37 38 = -17672631900 := by decide +kernel
theorem k38_37_39 : coeff 38 37 39 = 17672631900 := by decide +kernel
theorem k38_37_40 : coeff 38 37 40 = 15905368710 := by decide +kernel
theorem k38_37_41 : coeff 38 37 41 = -15905368710 := by decide +kernel
theorem k38_38_36 : coeff 38 38 36 = 33578000610 := by decide +kernel
theorem k38_38_37 : coeff 38 38 37 = 0 := by decide +kernel
theorem k38_38_38 : coeff 38 38 38 = -35345263800 := by decide +kernel
theorem k38_38_39 : coeff 38 38 39 = 0 := by decide +kernel
theorem k38_38_40 : coeff 38 38 40 = 33578000610 := by decide +kernel
theorem k38_38_41 : coeff 38 38 41 = 0 := by decide +kernel
theorem k38_38_42 : coeff 38 38 42 = -28781143380 := by decide +kernel
end Queen75.ZI
