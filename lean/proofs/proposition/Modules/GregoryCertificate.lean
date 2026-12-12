import GregoryRows1
import GregoryRows2
import GregoryRows3
import GregoryRows4
import GregoryRows5
import GregoryRows6
import GregoryRows7
import GregoryRows8

theorem gregoryCertificateRow (n : ℕ) (hn : 0 < n) (hbound : n ≤ 114) :
    (n : ℚ) * gregoryCertificateCoeff n = -gregoryCertificateSum n n := by
  interval_cases n
  · exact gregoryRow1
  · exact gregoryRow2
  · exact gregoryRow3
  · exact gregoryRow4
  · exact gregoryRow5
  · exact gregoryRow6
  · exact gregoryRow7
  · exact gregoryRow8
  · exact gregoryRow9
  · exact gregoryRow10
  · exact gregoryRow11
  · exact gregoryRow12
  · exact gregoryRow13
  · exact gregoryRow14
  · exact gregoryRow15
  · exact gregoryRow16
  · exact gregoryRow17
  · exact gregoryRow18
  · exact gregoryRow19
  · exact gregoryRow20
  · exact gregoryRow21
  · exact gregoryRow22
  · exact gregoryRow23
  · exact gregoryRow24
  · exact gregoryRow25
  · exact gregoryRow26
  · exact gregoryRow27
  · exact gregoryRow28
  · exact gregoryRow29
  · exact gregoryRow30
  · exact gregoryRow31
  · exact gregoryRow32
  · exact gregoryRow33
  · exact gregoryRow34
  · exact gregoryRow35
  · exact gregoryRow36
  · exact gregoryRow37
  · exact gregoryRow38
  · exact gregoryRow39
  · exact gregoryRow40
  · exact gregoryRow41
  · exact gregoryRow42
  · exact gregoryRow43
  · exact gregoryRow44
  · exact gregoryRow45
  · exact gregoryRow46
  · exact gregoryRow47
  · exact gregoryRow48
  · exact gregoryRow49
  · exact gregoryRow50
  · exact gregoryRow51
  · exact gregoryRow52
  · exact gregoryRow53
  · exact gregoryRow54
  · exact gregoryRow55
  · exact gregoryRow56
  · exact gregoryRow57
  · exact gregoryRow58
  · exact gregoryRow59
  · exact gregoryRow60
  · exact gregoryRow61
  · exact gregoryRow62
  · exact gregoryRow63
  · exact gregoryRow64
  · exact gregoryRow65
  · exact gregoryRow66
  · exact gregoryRow67
  · exact gregoryRow68
  · exact gregoryRow69
  · exact gregoryRow70
  · exact gregoryRow71
  · exact gregoryRow72
  · exact gregoryRow73
  · exact gregoryRow74
  · exact gregoryRow75
  · exact gregoryRow76
  · exact gregoryRow77
  · exact gregoryRow78
  · exact gregoryRow79
  · exact gregoryRow80
  · exact gregoryRow81
  · exact gregoryRow82
  · exact gregoryRow83
  · exact gregoryRow84
  · exact gregoryRow85
  · exact gregoryRow86
  · exact gregoryRow87
  · exact gregoryRow88
  · exact gregoryRow89
  · exact gregoryRow90
  · exact gregoryRow91
  · exact gregoryRow92
  · exact gregoryRow93
  · exact gregoryRow94
  · exact gregoryRow95
  · exact gregoryRow96
  · exact gregoryRow97
  · exact gregoryRow98
  · exact gregoryRow99
  · exact gregoryRow100
  · exact gregoryRow101
  · exact gregoryRow102
  · exact gregoryRow103
  · exact gregoryRow104
  · exact gregoryRow105
  · exact gregoryRow106
  · exact gregoryRow107
  · exact gregoryRow108
  · exact gregoryRow109
  · exact gregoryRow110
  · exact gregoryRow111
  · exact gregoryRow112
  · exact gregoryRow113
  · exact gregoryRow114
