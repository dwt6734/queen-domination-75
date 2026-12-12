import Queen75.DoubleData00
import Queen75.DoubleData01
import Queen75.DoubleData02
import Queen75.DoubleData03
import Queen75.DoubleData04
import Queen75.DoubleData05
import Queen75.DoubleData06
import Queen75.DoubleData07
import Queen75.DoubleData08
import Queen75.DoubleData09
import Queen75.DoubleData10
import Queen75.DoubleData11
import Queen75.DoubleData12
import Queen75.DoubleData13
import Queen75.DoubleData14
import Queen75.DoubleData15

namespace Queen75.Double
open Queen75.Radii
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem all_checked : ∀ zk ∈ table, Checked zk := by
  intro zk hz
  unfold table at hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row0
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row1
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row2
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row3
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row4
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row5
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row6
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row7
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row8
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row9
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row10
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row11
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row12
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row13
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row14
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row15
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row16
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row17
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row18
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row19
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row20
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row21
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row22
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row23
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row24
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row25
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row26
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row27
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row28
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row29
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row30
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row31
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row32
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row33
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row34
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row35
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row36
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row37
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row38
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row39
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row40
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row41
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row42
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row43
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row44
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row45
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row46
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row47
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row48
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row49
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row50
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row51
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row52
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row53
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row54
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row55
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row56
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row57
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row58
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row59
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row60
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row61
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row62
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row63
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row64
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row65
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row66
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row67
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row68
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row69
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row70
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row71
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row72
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row73
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row74
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row75
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row76
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row77
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row78
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row79
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row80
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row81
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row82
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row83
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row84
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row85
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row86
  rcases List.mem_cons.mp hz with rfl|hz
  · exact row87
  contradiction

end Queen75.Double
