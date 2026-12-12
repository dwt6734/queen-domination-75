import Queen75.FortyH
import Queen75.FortyOptions
import Queen75.FortyFinalDefs

/-!
# Short blocks of configurations with a common label list

The concatenation is checked against the exact initial list. The
block boundary has no mathematical significance.
-/
namespace Queen75.Forty

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
abbrev Batch := List Int × List (List Nat × Int)
private def line0 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line1 : List Nat := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20]
private def line2 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 22]
private def line3 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 22]
private def line4 : List Int := [-22, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 22]
private def line5 : List Int := [-22, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line6 : List Int := [-22, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line7 : List Nat := [4, 6, 8, 10, 12, 14, 16, 18, 20, 22]
private def line8 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 26]
private def line9 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 26]
private def line10 : List Int := [-26, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 26]
private def line11 : List Int := [-26, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line12 : List Int := [-26, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line13 : List Nat := [6, 8, 10, 12, 14, 16, 18, 20, 22, 24]
private def line14 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 30]
private def line15 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 30]
private def line16 : List Int := [-30, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 30]
private def line17 : List Int := [-30, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line18 : List Int := [-30, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line19 : List Nat := [8, 10, 12, 14, 16, 18, 20, 22, 24, 26]
private def line20 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 34]
private def line21 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 34]
private def line22 : List Int := [-34, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 34]
private def line23 : List Int := [-34, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line24 : List Int := [-34, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line25 : List Nat := [10, 12, 14, 16, 18, 20, 22, 24, 26, 28]
private def line26 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 38]
private def line27 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 38]
private def line28 : List Int := [-38, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 38]
private def line29 : List Int := [-38, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line30 : List Int := [-38, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line31 : List Int := [-48, -42, -36, -30, -24, -18, -12, -6, -2, 0, 2, 6, 12, 18, 24, 30, 36, 42, 48]
private def line32 : List Nat := [2, 4, 8, 10, 14, 16, 20, 22, 26, 28]
private def line33 : List Int := [-48, -42, -36, -30, -24, -18, -12, -6, 0, 2, 6, 12, 18, 24, 30, 36, 42, 48, 54]
private def line34 : List Int := [-48, -42, -36, -30, -24, -18, -12, -6, -2, 0, 6, 12, 18, 24, 30, 36, 42, 48, 54]
private def line35 : List Int := [-54, -48, -42, -36, -30, -24, -18, -12, -6, 0, 6, 12, 18, 24, 30, 36, 42, 48, 54]
private def line36 : List Int := [-54, -48, -42, -36, -30, -24, -18, -12, -6, 0, 2, 6, 12, 18, 24, 30, 36, 42, 48]
private def line37 : List Int := [-54, -48, -42, -36, -30, -24, -18, -12, -6, -2, 0, 6, 12, 18, 24, 30, 36, 42, 48]
private def line38 : List Nat := [12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
private def line39 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 42]
private def line40 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 42]
private def line41 : List Int := [-42, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 42]
private def line42 : List Int := [-42, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line43 : List Int := [-42, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line44 : List Nat := [14, 16, 18, 20, 22, 24, 26, 28, 30, 32]
private def line45 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 46]
private def line46 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 46]
private def line47 : List Int := [-46, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 46]
private def line48 : List Int := [-46, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line49 : List Int := [-46, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line50 : List Int := [-48, -42, -36, -30, -24, -18, -12, -10, -6, 0, 6, 10, 12, 18, 24, 30, 36, 42, 48]
private def line51 : List Nat := [2, 4, 8, 10, 14, 16, 20, 22, 26, 32]
private def line52 : List Int := [-48, -42, -36, -30, -24, -18, -12, -6, 0, 6, 10, 12, 18, 24, 30, 36, 42, 48, 54]
private def line53 : List Int := [-48, -42, -36, -30, -24, -18, -12, -10, -6, 0, 6, 12, 18, 24, 30, 36, 42, 48, 54]
private def line54 : List Int := [-54, -48, -42, -36, -30, -24, -18, -12, -6, 0, 6, 10, 12, 18, 24, 30, 36, 42, 48]
private def line55 : List Int := [-54, -48, -42, -36, -30, -24, -18, -12, -10, -6, 0, 6, 12, 18, 24, 30, 36, 42, 48]
private def line56 : List Nat := [16, 18, 20, 22, 24, 26, 28, 30, 32, 34]
private def line57 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 50]
private def line58 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 50]
private def line59 : List Int := [-50, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 50]
private def line60 : List Int := [-50, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line61 : List Int := [-50, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]
private def line62 : List Int := [-48, -42, -36, -30, -24, -18, -14, -12, -6, 0, 6, 12, 14, 18, 24, 30, 36, 42, 48]
private def line63 : List Nat := [2, 4, 8, 10, 14, 16, 20, 22, 28, 34]
private def line64 : List Int := [-48, -42, -36, -30, -24, -18, -12, -6, 0, 6, 12, 14, 18, 24, 30, 36, 42, 48, 54]
private def line65 : List Int := [-48, -42, -36, -30, -24, -18, -14, -12, -6, 0, 6, 12, 18, 24, 30, 36, 42, 48, 54]
private def line66 : List Int := [-54, -48, -42, -36, -30, -24, -18, -12, -6, 0, 6, 12, 14, 18, 24, 30, 36, 42, 48]
private def line67 : List Int := [-54, -48, -42, -36, -30, -24, -18, -14, -12, -6, 0, 6, 12, 18, 24, 30, 36, 42, 48]
private def line68 : List Nat := [18, 20, 22, 24, 26, 28, 30, 32, 34, 36]
private def line69 : List Int := [-16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 54]
private def line70 : List Int := [-18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 54]
private def line71 : List Int := [-54, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 54]
private def line72 : List Int := [-54, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18]
private def line73 : List Int := [-54, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16]

def batches : List Batch :=
  [(line0,[(line1,2),(line1,4),(line1,6),(line1,8),(line1,10),(line1,12),(line1,14),(line1,16),(line1,18),(line1,20)]),
   (line0,[(line1,-2),(line1,-4),(line1,-6),(line1,-8),(line1,-10),(line1,-12),(line1,-14),(line1,-16),(line1,-18),(line1,-20)]),
   (line2,[(line1,-20)]),
   (line3,[(line1,-2)]),
   (line4,[(line1,2),(line1,4),(line1,6),(line1,8),(line1,10),(line1,12),(line1,14),(line1,16),(line1,18),(line1,20)]),
   (line4,[(line1,-2),(line1,-4),(line1,-6),(line1,-8),(line1,-10),(line1,-12),(line1,-14),(line1,-16),(line1,-18),(line1,-20)]),
   (line5,[(line1,2)]),
   (line6,[(line1,20)]),
   (line0,[(line7,4),(line7,6),(line7,8),(line7,10),(line7,12),(line7,14),(line7,16),(line7,18),(line7,20),(line7,22)]),
   (line0,[(line7,-4),(line7,-6),(line7,-8),(line7,-10),(line7,-12),(line7,-14),(line7,-16),(line7,-18),(line7,-20),(line7,-22)]),
   (line8,[(line7,-22)]),
   (line9,[(line7,-4)]),
   (line10,[(line7,4),(line7,6),(line7,8),(line7,10),(line7,12),(line7,14),(line7,16),(line7,18),(line7,20),(line7,22)]),
   (line10,[(line7,-4),(line7,-6),(line7,-8),(line7,-10),(line7,-12),(line7,-14),(line7,-16),(line7,-18),(line7,-20),(line7,-22)]),
   (line11,[(line7,4)]),
   (line12,[(line7,22)]),
   (line0,[(line13,6),(line13,8),(line13,10),(line13,12),(line13,14),(line13,16),(line13,18),(line13,20),(line13,22),(line13,24)]),
   (line0,[(line13,-6),(line13,-8),(line13,-10),(line13,-12),(line13,-14),(line13,-16),(line13,-18),(line13,-20),(line13,-22),(line13,-24)]),
   (line14,[(line13,-24)]),
   (line15,[(line13,-6)]),
   (line16,[(line13,6),(line13,8),(line13,10),(line13,12),(line13,14),(line13,16),(line13,18),(line13,20),(line13,22),(line13,24)]),
   (line16,[(line13,-6),(line13,-8),(line13,-10),(line13,-12),(line13,-14),(line13,-16),(line13,-18),(line13,-20),(line13,-22),(line13,-24)]),
   (line17,[(line13,6)]),
   (line18,[(line13,24)]),
   (line0,[(line19,8),(line19,10),(line19,12),(line19,14),(line19,16),(line19,18),(line19,20),(line19,22),(line19,24),(line19,26)]),
   (line0,[(line19,-8),(line19,-10),(line19,-12),(line19,-14),(line19,-16),(line19,-18),(line19,-20),(line19,-22),(line19,-24),(line19,-26)]),
   (line20,[(line19,-26)]),
   (line21,[(line19,-8)]),
   (line22,[(line19,8),(line19,10),(line19,12),(line19,14),(line19,16),(line19,18),(line19,20),(line19,22),(line19,24),(line19,26)]),
   (line22,[(line19,-8),(line19,-10),(line19,-12),(line19,-14),(line19,-16),(line19,-18),(line19,-20),(line19,-22),(line19,-24),(line19,-26)]),
   (line23,[(line19,8)]),
   (line24,[(line19,26)]),
   (line0,[(line25,10),(line25,12),(line25,14),(line25,16),(line25,18),(line25,20),(line25,22),(line25,24),(line25,26),(line25,28)]),
   (line0,[(line25,-10),(line25,-12),(line25,-14),(line25,-16),(line25,-18),(line25,-20),(line25,-22),(line25,-24),(line25,-26),(line25,-28)]),
   (line26,[(line25,-28)]),
   (line27,[(line25,-10)]),
   (line28,[(line25,10),(line25,12),(line25,14),(line25,16),(line25,18),(line25,20),(line25,22),(line25,24),(line25,26),(line25,28)]),
   (line28,[(line25,-10),(line25,-12),(line25,-14),(line25,-16),(line25,-18),(line25,-20),(line25,-22),(line25,-24),(line25,-26),(line25,-28)]),
   (line29,[(line25,10)]),
   (line30,[(line25,28)]),
   (line31,[(line32,2),(line32,4),(line32,8),(line32,10),(line32,14),(line32,16),(line32,20),(line32,22),(line32,26),(line32,28)]),
   (line31,[(line32,-2),(line32,-4),(line32,-8),(line32,-10),(line32,-14),(line32,-16),(line32,-20),(line32,-22),(line32,-26),(line32,-28)]),
   (line33,[(line32,-28)]),
   (line34,[(line32,-26)]),
   (line35,[(line32,2),(line32,4),(line32,8),(line32,10),(line32,14),(line32,16),(line32,20),(line32,22),(line32,26),(line32,28)]),
   (line35,[(line32,-2),(line32,-4),(line32,-8),(line32,-10),(line32,-14),(line32,-16),(line32,-20),(line32,-22),(line32,-26),(line32,-28)]),
   (line36,[(line32,26)]),
   (line37,[(line32,28)]),
   (line0,[(line38,12),(line38,14),(line38,16),(line38,18),(line38,20),(line38,22),(line38,24),(line38,26),(line38,28),(line38,30)]),
   (line0,[(line38,-12),(line38,-14),(line38,-16),(line38,-18),(line38,-20),(line38,-22),(line38,-24),(line38,-26),(line38,-28),(line38,-30)]),
   (line39,[(line38,-30)]),
   (line40,[(line38,-12)]),
   (line41,[(line38,12),(line38,14),(line38,16),(line38,18),(line38,20),(line38,22),(line38,24),(line38,26),(line38,28),(line38,30)]),
   (line41,[(line38,-12),(line38,-14),(line38,-16),(line38,-18),(line38,-20),(line38,-22),(line38,-24),(line38,-26),(line38,-28),(line38,-30)]),
   (line42,[(line38,12)]),
   (line43,[(line38,30)]),
   (line0,[(line44,14),(line44,16),(line44,18),(line44,20),(line44,22),(line44,24),(line44,26),(line44,28),(line44,30),(line44,32)]),
   (line0,[(line44,-14),(line44,-16),(line44,-18),(line44,-20),(line44,-22),(line44,-24),(line44,-26),(line44,-28),(line44,-30),(line44,-32)]),
   (line45,[(line44,-32)]),
   (line46,[(line44,-14)]),
   (line47,[(line44,14),(line44,16),(line44,18),(line44,20),(line44,22),(line44,24),(line44,26),(line44,28),(line44,30),(line44,32)]),
   (line47,[(line44,-14),(line44,-16),(line44,-18),(line44,-20),(line44,-22),(line44,-24),(line44,-26),(line44,-28),(line44,-30),(line44,-32)]),
   (line48,[(line44,14)]),
   (line49,[(line44,32)]),
   (line50,[(line51,2),(line51,4),(line51,8),(line51,10),(line51,14),(line51,16),(line51,20),(line51,22),(line51,26),(line51,32)]),
   (line50,[(line51,-2),(line51,-4),(line51,-8),(line51,-10),(line51,-14),(line51,-16),(line51,-20),(line51,-22),(line51,-26),(line51,-32)]),
   (line52,[(line51,-32)]),
   (line53,[(line51,-22)]),
   (line35,[(line51,2),(line51,4),(line51,8),(line51,10),(line51,14),(line51,16),(line51,20),(line51,22),(line51,26),(line51,32)]),
   (line35,[(line51,-2),(line51,-4),(line51,-8),(line51,-10),(line51,-14),(line51,-16),(line51,-20),(line51,-22),(line51,-26),(line51,-32)]),
   (line54,[(line51,22)]),
   (line55,[(line51,32)]),
   (line0,[(line56,16),(line56,18),(line56,20),(line56,22),(line56,24),(line56,26),(line56,28),(line56,30),(line56,32),(line56,34)]),
   (line0,[(line56,-16),(line56,-18),(line56,-20),(line56,-22),(line56,-24),(line56,-26),(line56,-28),(line56,-30),(line56,-32),(line56,-34)]),
   (line57,[(line56,-34)]),
   (line58,[(line56,-16)]),
   (line59,[(line56,16),(line56,18),(line56,20),(line56,22),(line56,24),(line56,26),(line56,28),(line56,30),(line56,32),(line56,34)]),
   (line59,[(line56,-16),(line56,-18),(line56,-20),(line56,-22),(line56,-24),(line56,-26),(line56,-28),(line56,-30),(line56,-32),(line56,-34)]),
   (line60,[(line56,16)]),
   (line61,[(line56,34)]),
   (line62,[(line63,2),(line63,4),(line63,8),(line63,10),(line63,14),(line63,16),(line63,20),(line63,22),(line63,28),(line63,34)]),
   (line62,[(line63,-2),(line63,-4),(line63,-8),(line63,-10),(line63,-14),(line63,-16),(line63,-20),(line63,-22),(line63,-28),(line63,-34)]),
   (line64,[(line63,-34)]),
   (line65,[(line63,-20)]),
   (line35,[(line63,2),(line63,4),(line63,8),(line63,10),(line63,14),(line63,16),(line63,20),(line63,22),(line63,28),(line63,34)]),
   (line35,[(line63,-2),(line63,-4),(line63,-8),(line63,-10),(line63,-14),(line63,-16),(line63,-20),(line63,-22),(line63,-28),(line63,-34)]),
   (line66,[(line63,20)]),
   (line67,[(line63,34)]),
   (line0,[(line68,18),(line68,20),(line68,22),(line68,24),(line68,26),(line68,28),(line68,30),(line68,32),(line68,34),(line68,36)]),
   (line0,[(line68,-18),(line68,-20),(line68,-22),(line68,-24),(line68,-26),(line68,-28),(line68,-30),(line68,-32),(line68,-34),(line68,-36)]),
   (line69,[(line68,-36)]),
   (line70,[(line68,-18)]),
   (line71,[(line68,18),(line68,20),(line68,22),(line68,24),(line68,26),(line68,28),(line68,30),(line68,32),(line68,34),(line68,36)]),
   (line71,[(line68,-18),(line68,-20),(line68,-22),(line68,-24),(line68,-26),(line68,-28),(line68,-30),(line68,-32),(line68,-34),(line68,-36)]),
   (line72,[(line68,18)]),
   (line73,[(line68,36)])]

def expand (a : Batch) := a.2.map (fun b => (b.1,b.2,a.1))

def screen (a : Batch) : Bool :=
  (opts a.1).all fun p => a.2.all fun b => test b.1 b.2 a.1 p.1 p.2

end Queen75.Forty
