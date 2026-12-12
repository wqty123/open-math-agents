import E19m.CyclicTerminalOracle

open E19CyclicTerminalOracle
open E19Atomic E19AtomicMask

def blocks0 : List Nat := [7,56,73,448,1537,6145]
def w0 : Nat := 0x13300342c87524a2
def blocks1 : List Nat := [7,56,73,448,1537,2058]
def w1 : Nat := 0x83086060564514e9
def blocks2 : List Nat := [7,56,73,448,1537,2562]
def w2 : Nat := 0x83086060564514e9
def blocks3 : List Nat := [7,56,73,448,1537,6152]
def w3 : Nat := 0xc3ad032854649002
def blocks4 : List Nat := [7,56,137,448,1537,2120]
def w4 : Nat := 0x75a0ca1952460041
def blocks5 : List Nat := [7,56,193,776,1041,2057]
def w5 : Nat := 0x75a0ca1952460041
def blocks6 : List Nat := [7,56,74,448,1537,2057]
def w6 : Nat := 0xc3ad032854649002
def blocks7 : List Nat := [7,56,448,522,1537,2057]
def w7 : Nat := 0x358945310e10250c
def blocks8 : List Nat := [7,56,193,776,1042,2057]
def w8 : Nat := 0xb488a019d4c0a0c4
def blocks9 : List Nat := [7,56,193,776,1090,2057]
def w9 : Nat := 0x10246b130e5428c4
def blocks10 : List Nat := [7,56,448,1537,2057,2562]
def w10 : Nat := 0x86254110d6521cc0
def blocks11 : List Nat := [7,56,193,769,3073,4105]
def w11 : Nat := 0x75a0ca1952460041
def blocks12 : List Nat := [7,56,193,776,3073,4105]
def w12 : Nat := 0x75a0ca1952460041
def blocks13 : List Nat := [7,56,448,1537,2058,4105]
def w13 : Nat := 0x13300342c87524a2
def blocks14 : List Nat := [7,56,448,1537,2562,4105]
def w14 : Nat := 0x11150a5b0e919880
def blocks15 : List Nat := [7,56,448,1537,2120,4105]
def w15 : Nat := 0xc3ad032854649002
def blocks16 : List Nat := [7,56,81,448,1537,2057]
def w16 : Nat := 0x4624e832c0308945
def blocks17 : List Nat := [7,56,81,448,3584,4105]
def w17 : Nat := 0x30ac875218928046
def blocks18 : List Nat := [7,56,81,448,1537,2058]
def w18 : Nat := 0x4624e832c0308945
def blocks19 : List Nat := [7,56,81,448,1537,6152]
def w19 : Nat := 0xc3ad032854649002
def blocks20 : List Nat := [7,56,73,145,448,3584]
def w20 : Nat := 0x1521265806711584
def blocks21 : List Nat := [7,56,145,448,1537,2120]
def w21 : Nat := 0xb488a019d4c0a0c4
def blocks22 : List Nat := [7,56,193,273,776,3073]
def w22 : Nat := 0x75a0ca1952460041
def blocks23 : List Nat := [7,56,73,448,529,3584]
def w23 : Nat := 0x262c65400c74a824
def blocks24 : List Nat := [7,56,193,769,1033,2065]
def w24 : Nat := 0x44a027600c22a86b
def blocks25 : List Nat := [7,56,448,521,1089,2065]
def w25 : Nat := 0x100d68230ca11527
def blocks26 : List Nat := [7,56,74,448,1537,2065]
def w26 : Nat := 0x101d6418928628c5
def blocks27 : List Nat := [7,56,448,522,1537,2065]
def w27 : Nat := 0x25a0a70914019989
def blocks28 : List Nat := [7,56,448,1537,2058,2065]
def w28 : Nat := 0xc3ad032854649002
def blocks29 : List Nat := [7,56,448,521,1042,2065]
def w29 : Nat := 0x100d68230ca11527
def blocks30 : List Nat := [7,56,193,776,1042,2065]
def w30 : Nat := 0x75a0ca1952460041
def blocks31 : List Nat := [7,56,193,776,1090,2065]
def w31 : Nat := 0x548ce05850a33044
def blocks32 : List Nat := [7,56,448,1537,2065,2120]
def w32 : Nat := 0x83086060564514e9
def blocks33 : List Nat := [7,56,448,1537,2065,6152]
def w33 : Nat := 0xc3ad032854649002
def blocks34 : List Nat := [7,56,448,1537,2057,4113]
def w34 : Nat := 0x13300342c87524a2
def blocks35 : List Nat := [7,56,193,776,3073,4113]
def w35 : Nat := 0x75a0ca1952460041
def blocks36 : List Nat := [7,56,448,1537,2058,4113]
def w36 : Nat := 0xc32c8a2840838923
def blocks37 : List Nat := [7,56,448,1537,2120,4113]
def w37 : Nat := 0x45954c080c81a447
def blocks38 : List Nat := [7,56,448,521,1041,2081]
def w38 : Nat := 0x642822200ab19d89
def blocks39 : List Nat := [7,56,193,776,1041,2081]
def w39 : Nat := 0x642822200ab19d89
def blocks40 : List Nat := [7,56,448,577,3584,4105]
def w40 : Nat := 0xb0892651ca320188
def blocks41 : List Nat := [7,56,448,522,1537,2113]
def w41 : Nat := 0x6290b3142348887
def blocks42 : List Nat := [7,56,448,1537,2058,2113]
def w42 : Nat := 0xc3ad032854649002
def blocks43 : List Nat := [7,56,448,521,1042,2113]
def w43 : Nat := 0x6290b3142348887
def blocks44 : List Nat := [7,56,448,1537,2057,4161]
def w44 : Nat := 0x3518494040c3ac85
def blocks45 : List Nat := [7,56,448,1537,2058,4161]
def w45 : Nat := 0x12488399650b143
def blocks46 : List Nat := [7,56,193,776,1041,2305]
def w46 : Nat := 0x642822200ab19d89
def blocks47 : List Nat := [7,56,193,776,1042,2305]
def w47 : Nat := 0x54a06a32c4760024
def blocks48 : List Nat := [7,56,193,776,1042,3073]
def w48 : Nat := 0x642822200ab19d89
def blocks49 : List Nat := [7,56,193,776,1090,3073]
def w49 : Nat := 0x75a0ca1952460041
def blocks50 : List Nat := [7,25,97,385,1537,6145]
def w50 : Nat := 0x24848a3986558188
def blocks51 : List Nat := [7,56,448,1537,2058,6145]
def w51 : Nat := 0xc3ad032854649002
def blocks52 : List Nat := [7,56,448,1537,2562,6145]
def w52 : Nat := 0x8098ac2256238143
def blocks53 : List Nat := [7,56,448,1537,2120,6145]
def w53 : Nat := 0x7604043086a5a505
def blocks54 : List Nat := [7,56,74,193,776,3073]
def w54 : Nat := 0x75a0ca1952460041
def blocks55 : List Nat := [7,56,138,448,1537,2120]
def w55 : Nat := 0x86254110d6521cc0
def blocks56 : List Nat := [7,56,448,522,1537,2120]
def w56 : Nat := 0xb488a019d4c0a0c4
def blocks57 : List Nat := [7,56,193,776,1041,2058]
def w57 : Nat := 0x642822200ab19d89
def blocks58 : List Nat := [7,56,193,776,3073,4106]
def w58 : Nat := 0x75a0ca1952460041
def blocks59 : List Nat := [7,56,82,448,3584,4105]
def w59 : Nat := 0x349984095403890b
def blocks60 : List Nat := [7,56,82,448,1537,2058]
def w60 : Nat := 0x9598a32290c08047
def blocks61 : List Nat := [7,56,82,448,1537,6152]
def w61 : Nat := 0xc3ad032854649002
def blocks62 : List Nat := [7,56,73,146,448,3584]
def w62 : Nat := 0x1521265806711584
def blocks63 : List Nat := [7,56,146,448,1537,2120]
def w63 : Nat := 0xa0a5050316619c82
def blocks64 : List Nat := [7,56,193,274,776,3073]
def w64 : Nat := 0xb488a019d4c0a0c4
def blocks65 : List Nat := [7,56,73,448,530,3584]
def w65 : Nat := 0x332c2912140614e4
def blocks66 : List Nat := [7,56,448,530,1537,2058]
def w66 : Nat := 0x8515623b02022466
def blocks67 : List Nat := [7,56,448,530,1537,2120]
def w67 : Nat := 0x7604043086a5a505
def blocks68 : List Nat := [7,56,448,530,1537,6152]
def w68 : Nat := 0x86254110d6521cc0
def blocks69 : List Nat := [7,56,448,1537,2066,2120]
def w69 : Nat := 0x7604043086a5a505
def blocks70 : List Nat := [7,56,448,3584,4105,4114]
def w70 : Nat := 0x11106831d454b00b
def blocks71 : List Nat := [7,56,448,1537,2120,4114]
def w71 : Nat := 0x7604043086a5a505
def blocks72 : List Nat := [7,56,448,578,3584,4105]
def w72 : Nat := 0x90202351185308eb
def blocks73 : List Nat := [7,56,448,578,1537,6152]
def w73 : Nat := 0x100d68230ca11527
def blocks74 : List Nat := [7,56,448,3584,4105,4162]
def w74 : Nat := 0xb09c051a9043244c
def blocks75 : List Nat := [7,56,448,1537,2058,4162]
def w75 : Nat := 0xc5052838d62010c5
def blocks76 : List Nat := [7,56,448,1537,2120,2562]
def w76 : Nat := 0xc3ad032854649002
def blocks77 : List Nat := [7,56,448,1537,2120,4610]
def w77 : Nat := 0x86254110d6521cc0
def blocks78 : List Nat := [7,56,448,1036,1537,2562]
def w78 : Nat := 0x100d68230ca11527
def blocks79 : List Nat := [7,56,84,448,1537,2058]
def w79 : Nat := 0x4624e832c0308945
def blocks80 : List Nat := [7,56,448,532,1537,2058]
def w80 : Nat := 0x8608e1224c050d65
def blocks81 : List Nat := [7,56,448,1537,2058,2116]
def w81 : Nat := 0x432c454a0ea0046c
def blocks82 : List Nat := [7,56,448,1537,2562,3076]
def w82 : Nat := 0x83086060564514e9
def blocks83 : List Nat := [7,56,448,521,1089,2120]
def w83 : Nat := 0x100d68230ca11527
def blocks84 : List Nat := [7,56,448,1537,2120,4232]
def w84 : Nat := 0x75a0ca1952460041
def blocks85 : List Nat := [7,56,193,776,1090,6152]
def w85 : Nat := 0x75a0ca1952460041
def blocks86 : List Nat := [7,56,448,592,1537,2058]
def w86 : Nat := 0x30b1042804959cca
def blocks87 : List Nat := [7,56,448,1537,2120,2192]
def w87 : Nat := 0x83086060564514e9
def blocks88 : List Nat := [7,56,448,1537,2120,4240]
def w88 : Nat := 0x86254110d6521cc0
def blocks89 : List Nat := [7,56,193,776,1090,2320]
def w89 : Nat := 0x548ce05850a33044
def blocks90 : List Nat := [7,56,448,1537,2058,4624]
def w90 : Nat := 0x83086060564514e9
def blocks91 : List Nat := [7,56,193,776,1042,2368]
def w91 : Nat := 0x75a0ca1952460041
def blocks92 : List Nat := [7,56,448,3584,4105,4672]
def w92 : Nat := 0xb0892651ca320188
def blocks93 : List Nat := [7,56,448,522,1537,2121]
def w93 : Nat := 0x13300342c87524a2
def blocks94 : List Nat := [7,56,448,1537,2121,2562]
def w94 : Nat := 0xc3ad032854649002
def blocks95 : List Nat := [7,56,448,1537,2121,6658]
def w95 : Nat := 0xc3ad032854649002
def blocks96 : List Nat := [7,56,448,1537,2058,4169]
def w96 : Nat := 0xc32c8a2840838923
def blocks97 : List Nat := [7,56,448,1537,2562,4169]
def w97 : Nat := 0x462c673144052428
def blocks98 : List Nat := [7,56,448,1537,2570,4169]
def w98 : Nat := 0xc32c8a2840838923
def blocks99 : List Nat := [7,56,74,448,1537,2185]
def w99 : Nat := 0x7604043086a5a505
def blocks100 : List Nat := [7,56,448,586,1537,2185]
def w100 : Nat := 0x6220a010d4c0a4eb
def blocks101 : List Nat := [7,56,448,1537,2120,4233]
def w101 : Nat := 0xc3ad032854649002
def blocks102 : List Nat := [7,56,448,586,3585,4233]
def w102 : Nat := 0x53816a2312618901
def blocks103 : List Nat := [7,56,448,1537,2122,4233]
def w103 : Nat := 0x75a0ca1952460041
def blocks104 : List Nat := [7,56,193,322,777,3588]
def w104 : Nat := 0x75a0ca1952460041
def blocks105 : List Nat := [7,56,193,322,777,7680]
def w105 : Nat := 0xb488a019d4c0a0c4
def blocks106 : List Nat := [7,56,193,834,1289,3202]
def w106 : Nat := 0x6524ac02c4121c68
def blocks107 : List Nat := [7,56,193,834,1289,3204]
def w107 : Nat := 0x40086551d213216c
def blocks108 : List Nat := [7,56,193,834,1162,2313]
def w108 : Nat := 0x240c0a59c8c284c9
def blocks109 : List Nat := [7,56,193,1794,2313,6210]
def w109 : Nat := 0x919c262296011588
def blocks110 : List Nat := [7,56,74,193,1794,2313]
def w110 : Nat := 0x6524ac02c4121c68
def blocks111 : List Nat := [7,56,193,834,1164,2313]
def w111 : Nat := 0x75a0ca1952460041
def blocks112 : List Nat := [7,56,193,322,1548,2313]
def w112 : Nat := 0x70194b608a141069
def blocks113 : List Nat := [7,56,193,1794,2313,6212]
def w113 : Nat := 0x75a0ca1952460041
def blocks114 : List Nat := [7,56,193,834,1412,2313]
def w114 : Nat := 0x24848a3986558188
def blocks115 : List Nat := [7,56,193,322,1668,2313]
def w115 : Nat := 0x24848a3986558188
def blocks116 : List Nat := [7,56,74,193,1796,2313]
def w116 : Nat := 0xc188e452169014c1
def blocks117 : List Nat := [7,56,74,193,1808,2313]
def w117 : Nat := 0xc3ad032854649002
def blocks118 : List Nat := [7,56,193,322,3585,4361]
def w118 : Nat := 0x54a06a32c4760024
def blocks119 : List Nat := [7,56,193,1794,2122,4361]
def w119 : Nat := 0xc3ad032854649002
def blocks120 : List Nat := [7,56,193,834,3082,4361]
def w120 : Nat := 0xc3ad032854649002
def blocks121 : List Nat := [7,56,193,834,3202,4361]
def w121 : Nat := 0x7480624194461561
def blocks122 : List Nat := [7,56,193,1794,2124,4361]
def w122 : Nat := 0xc3ad032854649002
def blocks123 : List Nat := [7,56,193,834,3084,4361]
def w123 : Nat := 0x919c262296011588
def blocks124 : List Nat := [7,56,193,1794,2372,4361]
def w124 : Nat := 0x352182284044acc7
def blocks125 : List Nat := [7,56,193,834,3204,4361]
def w125 : Nat := 0x43890c48c2a28166
def blocks126 : List Nat := [7,56,193,322,3588,4361]
def w126 : Nat := 0x6220a010d4c0a4eb
def blocks127 : List Nat := [7,56,193,322,3592,4361]
def w127 : Nat := 0x8515623b02022466
def blocks128 : List Nat := [7,56,74,193,3840,4361]
def w128 : Nat := 0x100d68230ca11527
def blocks129 : List Nat := [7,56,193,266,1554,2569]
def w129 : Nat := 0xb380a440d8a10526
def blocks130 : List Nat := [7,56,193,332,1794,2569]
def w130 : Nat := 0x75a0ca1952460041
def blocks131 : List Nat := [7,56,193,834,1292,2569]
def w131 : Nat := 0x240c854b0cb00547
def blocks132 : List Nat := [7,56,193,266,1556,2569]
def w132 : Nat := 0x101d6418928628c5
def blocks133 : List Nat := [7,56,193,1794,2372,2569]
def w133 : Nat := 0x101d6418928628c5
def blocks134 : List Nat := [7,56,193,266,1604,2569]
def w134 : Nat := 0x41206c485602a8c7
def blocks135 : List Nat := [7,56,193,834,1412,2569]
def w135 : Nat := 0x40086551d213216c
def blocks136 : List Nat := [7,56,193,322,1668,2569]
def w136 : Nat := 0x548ce05850a33044
def blocks137 : List Nat := [7,56,193,266,1796,2569]
def w137 : Nat := 0x42a92302cc111d0c
def blocks138 : List Nat := [7,56,193,1794,2569,6404]
def w138 : Nat := 0xc3ad032854649002
def blocks139 : List Nat := [7,56,193,266,1616,2569]
def w139 : Nat := 0x240c854b0cb00547
def blocks140 : List Nat := [7,56,193,1794,2569,6464]
def w140 : Nat := 0xb3b04a4980540483
def blocks141 : List Nat := [7,56,193,834,3329,4617]
def w141 : Nat := 0x35818440542498e5
def blocks142 : List Nat := [7,56,193,330,3840,4617]
def w142 : Nat := 0x100d68230ca11527
def blocks143 : List Nat := [7,56,193,3840,4418,4617]
def w143 : Nat := 0x100d68230ca11527
def blocks144 : List Nat := [7,56,193,266,3586,4617]
def w144 : Nat := 0x24848a3986558188
def blocks145 : List Nat := [7,56,193,1794,2316,4617]
def w145 : Nat := 0x75a0ca1952460041
def blocks146 : List Nat := [7,56,193,1794,2372,4617]
def w146 : Nat := 0x30ac875218928046
def blocks147 : List Nat := [7,56,193,266,3588,4617]
def w147 : Nat := 0x240c854b0cb00547
def blocks148 : List Nat := [7,56,193,322,3588,4617]
def w148 : Nat := 0x2228a159d83424c0
def blocks149 : List Nat := [7,56,193,1794,2376,4617]
def w149 : Nat := 0x6524ac02c4121c68
def blocks150 : List Nat := [7,56,193,266,3600,4617]
def w150 : Nat := 0x44a027600c22a86b
def blocks151 : List Nat := [7,56,193,273,776,3081]
def w151 : Nat := 0xc3ad032854649002
def blocks152 : List Nat := [7,56,193,266,529,3081]
def w152 : Nat := 0x7480624194461561
def blocks153 : List Nat := [7,56,193,266,769,3081]
def w153 : Nat := 0x7480624194461561
def blocks154 : List Nat := [7,56,193,322,769,3081]
def w154 : Nat := 0xc3ad032854649002
def blocks155 : List Nat := [7,56,82,193,776,3081]
def w155 : Nat := 0x10246b130e5428c4
def blocks156 : List Nat := [7,56,193,776,1042,3081]
def w156 : Nat := 0x642822200ab19d89
def blocks157 : List Nat := [7,56,193,776,1090,3081]
def w157 : Nat := 0x75a0ca1952460041
def blocks158 : List Nat := [7,56,193,266,592,3081]
def w158 : Nat := 0x7480624194461561
def blocks159 : List Nat := [7,56,74,193,785,3081]
def w159 : Nat := 0x6508a84806461c2b
def blocks160 : List Nat := [7,56,193,266,785,3081]
def w160 : Nat := 0x7480624194461561
def blocks161 : List Nat := [7,56,193,330,785,3081]
def w161 : Nat := 0x6508a84806461c2b
def blocks162 : List Nat := [7,56,193,330,769,3081]
def w162 : Nat := 0x642822200ab19d89
def blocks163 : List Nat := [7,56,193,338,776,3081]
def w163 : Nat := 0x959c480b0032a886
def blocks164 : List Nat := [7,56,193,266,594,3081]
def w164 : Nat := 0xc3ad032854649002
def blocks165 : List Nat := [7,56,193,776,1106,3081]
def w165 : Nat := 0x642822200ab19d89
def blocks166 : List Nat := [7,56,193,778,1106,3081]
def w166 : Nat := 0x959c480b0032a886
def blocks167 : List Nat := [7,56,74,193,786,3081]
def w167 : Nat := 0x6524ac02c4121c68
def blocks168 : List Nat := [7,56,193,769,1346,3081]
def w168 : Nat := 0xc3ad032854649002
def blocks169 : List Nat := [7,56,74,193,898,3081]
def w169 : Nat := 0xc3ad032854649002
def blocks170 : List Nat := [7,56,193,322,652,3081]
def w170 : Nat := 0xa42406111611b0a7
def blocks171 : List Nat := [7,56,193,330,652,3081]
def w171 : Nat := 0x642822200ab19d89
def blocks172 : List Nat := [7,56,74,193,780,3081]
def w172 : Nat := 0xc3ad032854649002
def blocks173 : List Nat := [7,56,193,340,778,3081]
def w173 : Nat := 0x4414c70ad221b140
def blocks174 : List Nat := [7,56,193,266,596,3081]
def w174 : Nat := 0x2285265110702d83
def blocks175 : List Nat := [7,56,193,778,1108,3081]
def w175 : Nat := 0x101d6418928628c5
def blocks176 : List Nat := [7,56,193,330,660,3081]
def w176 : Nat := 0x642822200ab19d89
def blocks177 : List Nat := [7,56,74,193,788,3081]
def w177 : Nat := 0x919c262296011588
def blocks178 : List Nat := [7,56,193,266,788,3081]
def w178 : Nat := 0x75a0ca1952460041
def blocks179 : List Nat := [7,56,193,778,1300,3081]
def w179 : Nat := 0x642822200ab19d89
def blocks180 : List Nat := [7,56,74,193,900,3081]
def w180 : Nat := 0x101d6418928628c5
def blocks181 : List Nat := [7,56,193,322,900,3081]
def w181 : Nat := 0x53054c380491a08b
def blocks182 : List Nat := [7,56,193,778,1360,3081]
def w182 : Nat := 0x53816a2312618901
def blocks183 : List Nat := [7,56,193,776,3090,5129]
def w183 : Nat := 0xc388642980a58509
def blocks184 : List Nat := [7,56,193,778,3090,5129]
def w184 : Nat := 0x26192551060404eb
def blocks185 : List Nat := [7,56,193,769,3138,5129]
def w185 : Nat := 0x548ce05850a33044
def blocks186 : List Nat := [7,56,193,776,3138,5129]
def w186 : Nat := 0x13300342c87524a2
def blocks187 : List Nat := [7,56,193,778,3092,5129]
def w187 : Nat := 0x75a0ca1952460041
def blocks188 : List Nat := [7,56,193,778,3152,5129]
def w188 : Nat := 0x45b121500c2414e3
def blocks189 : List Nat := [7,56,193,776,1041,6153]
def w189 : Nat := 0x75a0ca1952460041
def blocks190 : List Nat := [7,56,74,448,1537,6153]
def w190 : Nat := 0x13300342c87524a2
def blocks191 : List Nat := [7,56,448,522,1537,6153]
def w191 : Nat := 0x13300342c87524a2
def blocks192 : List Nat := [7,56,193,776,1042,6153]
def w192 : Nat := 0x611028381855a46a
def blocks193 : List Nat := [7,56,193,776,1090,6153]
def w193 : Nat := 0x611028381855a46a
def blocks194 : List Nat := [7,56,448,1537,2562,6153]
def w194 : Nat := 0x86254110d6521cc0
def blocks195 : List Nat := [7,56,193,776,1297,6153]
def w195 : Nat := 0x2285265110702d83
def blocks196 : List Nat := [7,56,193,778,1297,6153]
def w196 : Nat := 0xb40d26004ea61444
def blocks197 : List Nat := [7,56,193,266,1553,6153]
def w197 : Nat := 0x6508a84806461c2b
def blocks198 : List Nat := [7,56,193,330,1553,6153]
def w198 : Nat := 0x919c262296011588
def blocks199 : List Nat := [7,56,74,193,1793,6153]
def w199 : Nat := 0x41206c485602a8c7
def blocks200 : List Nat := [7,56,193,266,1793,6153]
def w200 : Nat := 0x6508a84806461c2b
def blocks201 : List Nat := [7,56,193,322,1793,6153]
def w201 : Nat := 0xc48ca03910a3044b
def blocks202 : List Nat := [7,56,193,330,1793,6153]
def w202 : Nat := 0x6508a84806461c2b
def blocks203 : List Nat := [7,56,193,769,1098,6153]
def w203 : Nat := 0x919c262296011588
def blocks204 : List Nat := [7,56,193,338,1800,6153]
def w204 : Nat := 0x6290b3142348887
def blocks205 : List Nat := [7,56,193,776,1106,6153]
def w205 : Nat := 0x128c4b3014941d84
def blocks206 : List Nat := [7,56,193,778,1106,6153]
def w206 : Nat := 0x959c480b0032a886
def blocks207 : List Nat := [7,56,193,1800,2130,6153]
def w207 : Nat := 0x6290b3142348887
def blocks208 : List Nat := [7,56,193,1800,2322,6153]
def w208 : Nat := 0x6290b3142348887
def blocks209 : List Nat := [7,56,193,266,1554,6153]
def w209 : Nat := 0x138c0a4888861965
def blocks210 : List Nat := [7,56,193,769,1346,6153]
def w210 : Nat := 0x138c0a4888861965
def blocks211 : List Nat := [7,56,193,1800,2370,6153]
def w211 : Nat := 0x6290b3142348887
def blocks212 : List Nat := [7,56,74,193,1794,6153]
def w212 : Nat := 0xc3812b52066204a2
def blocks213 : List Nat := [7,56,193,778,1100,6153]
def w213 : Nat := 0x91b0e202c28518a4
def blocks214 : List Nat := [7,56,193,834,1164,6153]
def w214 : Nat := 0x919c262296011588
def blocks215 : List Nat := [7,56,193,834,1292,6153]
def w215 : Nat := 0x4418a24a82c02ce3
def blocks216 : List Nat := [7,56,193,322,1548,6153]
def w216 : Nat := 0x13300342c87524a2
def blocks217 : List Nat := [7,56,193,778,1108,6153]
def w217 : Nat := 0x2285265110702d83
def blocks218 : List Nat := [7,56,193,778,1300,6153]
def w218 : Nat := 0x30b1042804959cca
def blocks219 : List Nat := [7,56,193,266,1556,6153]
def w219 : Nat := 0x5146c5a08649c41
def blocks220 : List Nat := [7,56,193,1794,2372,6153]
def w220 : Nat := 0x75a0ca1952460041
def blocks221 : List Nat := [7,56,193,266,1604,6153]
def w221 : Nat := 0x7480624194461561
def blocks222 : List Nat := [7,56,193,834,1412,6153]
def w222 : Nat := 0x919c262296011588
def blocks223 : List Nat := [7,56,193,322,1668,6153]
def w223 : Nat := 0xc3ad032854649002
def blocks224 : List Nat := [7,56,74,193,1796,6153]
def w224 : Nat := 0x30ac875218928046
def blocks225 : List Nat := [7,56,193,266,1796,6153]
def w225 : Nat := 0x90202351185308eb
def blocks226 : List Nat := [7,56,74,193,1800,6153]
def w226 : Nat := 0x6290b3142348887
def blocks227 : List Nat := [7,56,193,778,1360,6153]
def w227 : Nat := 0x6524ac02c4121c68
def blocks228 : List Nat := [7,56,193,266,1616,6153]
def w228 : Nat := 0x35818440542498e5
def blocks229 : List Nat := [7,56,74,193,1808,6153]
def w229 : Nat := 0x919c262296011588
def blocks230 : List Nat := [7,56,448,593,3584,4105]
def w230 : Nat := 0x2305672900860d2a
def blocks231 : List Nat := [7,56,448,521,1105,3586]
def w231 : Nat := 0x919c262296011588
def blocks232 : List Nat := [7,56,448,521,1105,7170]
def w232 : Nat := 0x23302a190055a127
def blocks233 : List Nat := [7,56,448,521,1105,7680]
def w233 : Nat := 0x4624e832c0308945
def blocks234 : List Nat := [7,56,448,522,1537,2129]
def w234 : Nat := 0x6090a86240b38943
def blocks235 : List Nat := [7,56,448,1537,2058,2129]
def w235 : Nat := 0xc3ad032854649002
def blocks236 : List Nat := [7,56,448,521,1042,2129]
def w236 : Nat := 0x4624e832c0308945
def blocks237 : List Nat := [7,56,448,1537,2129,6152]
def w237 : Nat := 0xc3ad032854649002
def blocks238 : List Nat := [7,56,448,1537,2129,2570]
def w238 : Nat := 0x919c262296011588
def blocks239 : List Nat := [7,56,448,1537,2129,6154]
def w239 : Nat := 0x86254110d6521cc0
def blocks240 : List Nat := [7,56,448,521,1554,2129]
def w240 : Nat := 0x4624e832c0308945
def blocks241 : List Nat := [7,56,448,521,1602,2129]
def w241 : Nat := 0x23302a190055a127
def blocks242 : List Nat := [7,56,448,1537,2057,4177]
def w242 : Nat := 0x252ce90150133064
def blocks243 : List Nat := [7,56,448,1537,2058,4177]
def w243 : Nat := 0x252ce90150133064
def blocks244 : List Nat := [7,56,448,1537,2570,4177]
def w244 : Nat := 0x252ce90150133064
def blocks245 : List Nat := [7,56,448,3585,4177,4618]
def w245 : Nat := 0x54a06a32c4760024
def blocks246 : List Nat := [7,56,448,1545,2578,4177]
def w246 : Nat := 0x54a06a32c4760024
def blocks247 : List Nat := [7,56,448,521,3090,4177]
def w247 : Nat := 0x22ac071a54821981
def blocks248 : List Nat := [7,56,448,1545,2626,4177]
def w248 : Nat := 0x54a06a32c4760024
def blocks249 : List Nat := [7,56,448,521,3138,4177]
def w249 : Nat := 0x75a0ca1952460041
def blocks250 : List Nat := [7,56,448,521,3586,4177]
def w250 : Nat := 0x72a0c11116c50123
def blocks251 : List Nat := [7,56,448,521,3648,4177]
def w251 : Nat := 0x23302a190055a127
def blocks252 : List Nat := [7,56,73,448,657,3584]
def w252 : Nat := 0x4418a24a82c02ce3
def blocks253 : List Nat := [7,56,448,657,3584,4169]
def w253 : Nat := 0x92a0ec1008a18566
def blocks254 : List Nat := [7,56,73,448,657,3586]
def w254 : Nat := 0x70194b608a141069
def blocks255 : List Nat := [7,56,73,450,657,3592]
def w255 : Nat := 0x511050b069118eb

theorem cyclic_row0_ok :
    (match cyclicOracle 13 w0 blocks0 with
     | some packed => termRowOK 13 w0 blocks0 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row1_ok :
    (match cyclicOracle 13 w1 blocks1 with
     | some packed => termRowOK 13 w1 blocks1 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row2_ok :
    (match cyclicOracle 13 w2 blocks2 with
     | some packed => termRowOK 13 w2 blocks2 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row3_ok :
    (match cyclicOracle 13 w3 blocks3 with
     | some packed => termRowOK 13 w3 blocks3 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row4_ok :
    (match cyclicOracle 13 w4 blocks4 with
     | some packed => termRowOK 13 w4 blocks4 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row5_ok :
    (match cyclicOracle 13 w5 blocks5 with
     | some packed => termRowOK 13 w5 blocks5 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row6_ok :
    (match cyclicOracle 13 w6 blocks6 with
     | some packed => termRowOK 13 w6 blocks6 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row7_ok :
    (match cyclicOracle 13 w7 blocks7 with
     | some packed => termRowOK 13 w7 blocks7 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row8_ok :
    (match cyclicOracle 13 w8 blocks8 with
     | some packed => termRowOK 13 w8 blocks8 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row9_ok :
    (match cyclicOracle 13 w9 blocks9 with
     | some packed => termRowOK 13 w9 blocks9 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row10_ok :
    (match cyclicOracle 13 w10 blocks10 with
     | some packed => termRowOK 13 w10 blocks10 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row11_ok :
    (match cyclicOracle 13 w11 blocks11 with
     | some packed => termRowOK 13 w11 blocks11 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row12_ok :
    (match cyclicOracle 13 w12 blocks12 with
     | some packed => termRowOK 13 w12 blocks12 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row13_ok :
    (match cyclicOracle 13 w13 blocks13 with
     | some packed => termRowOK 13 w13 blocks13 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row14_ok :
    (match cyclicOracle 13 w14 blocks14 with
     | some packed => termRowOK 13 w14 blocks14 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row15_ok :
    (match cyclicOracle 13 w15 blocks15 with
     | some packed => termRowOK 13 w15 blocks15 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row16_ok :
    (match cyclicOracle 13 w16 blocks16 with
     | some packed => termRowOK 13 w16 blocks16 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row17_ok :
    (match cyclicOracle 13 w17 blocks17 with
     | some packed => termRowOK 13 w17 blocks17 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row18_ok :
    (match cyclicOracle 13 w18 blocks18 with
     | some packed => termRowOK 13 w18 blocks18 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row19_ok :
    (match cyclicOracle 13 w19 blocks19 with
     | some packed => termRowOK 13 w19 blocks19 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row20_ok :
    (match cyclicOracle 13 w20 blocks20 with
     | some packed => termRowOK 13 w20 blocks20 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row21_ok :
    (match cyclicOracle 13 w21 blocks21 with
     | some packed => termRowOK 13 w21 blocks21 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row22_ok :
    (match cyclicOracle 13 w22 blocks22 with
     | some packed => termRowOK 13 w22 blocks22 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row23_ok :
    (match cyclicOracle 13 w23 blocks23 with
     | some packed => termRowOK 13 w23 blocks23 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row24_ok :
    (match cyclicOracle 13 w24 blocks24 with
     | some packed => termRowOK 13 w24 blocks24 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row25_ok :
    (match cyclicOracle 13 w25 blocks25 with
     | some packed => termRowOK 13 w25 blocks25 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row26_ok :
    (match cyclicOracle 13 w26 blocks26 with
     | some packed => termRowOK 13 w26 blocks26 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row27_ok :
    (match cyclicOracle 13 w27 blocks27 with
     | some packed => termRowOK 13 w27 blocks27 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row28_ok :
    (match cyclicOracle 13 w28 blocks28 with
     | some packed => termRowOK 13 w28 blocks28 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row29_ok :
    (match cyclicOracle 13 w29 blocks29 with
     | some packed => termRowOK 13 w29 blocks29 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row30_ok :
    (match cyclicOracle 13 w30 blocks30 with
     | some packed => termRowOK 13 w30 blocks30 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row31_ok :
    (match cyclicOracle 13 w31 blocks31 with
     | some packed => termRowOK 13 w31 blocks31 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row32_ok :
    (match cyclicOracle 13 w32 blocks32 with
     | some packed => termRowOK 13 w32 blocks32 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row33_ok :
    (match cyclicOracle 13 w33 blocks33 with
     | some packed => termRowOK 13 w33 blocks33 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row34_ok :
    (match cyclicOracle 13 w34 blocks34 with
     | some packed => termRowOK 13 w34 blocks34 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row35_ok :
    (match cyclicOracle 13 w35 blocks35 with
     | some packed => termRowOK 13 w35 blocks35 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row36_ok :
    (match cyclicOracle 13 w36 blocks36 with
     | some packed => termRowOK 13 w36 blocks36 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row37_ok :
    (match cyclicOracle 13 w37 blocks37 with
     | some packed => termRowOK 13 w37 blocks37 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row38_ok :
    (match cyclicOracle 13 w38 blocks38 with
     | some packed => termRowOK 13 w38 blocks38 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row39_ok :
    (match cyclicOracle 13 w39 blocks39 with
     | some packed => termRowOK 13 w39 blocks39 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row40_ok :
    (match cyclicOracle 13 w40 blocks40 with
     | some packed => termRowOK 13 w40 blocks40 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row41_ok :
    (match cyclicOracle 13 w41 blocks41 with
     | some packed => termRowOK 13 w41 blocks41 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row42_ok :
    (match cyclicOracle 13 w42 blocks42 with
     | some packed => termRowOK 13 w42 blocks42 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row43_ok :
    (match cyclicOracle 13 w43 blocks43 with
     | some packed => termRowOK 13 w43 blocks43 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row44_ok :
    (match cyclicOracle 13 w44 blocks44 with
     | some packed => termRowOK 13 w44 blocks44 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row45_ok :
    (match cyclicOracle 13 w45 blocks45 with
     | some packed => termRowOK 13 w45 blocks45 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row46_ok :
    (match cyclicOracle 13 w46 blocks46 with
     | some packed => termRowOK 13 w46 blocks46 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row47_ok :
    (match cyclicOracle 13 w47 blocks47 with
     | some packed => termRowOK 13 w47 blocks47 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row48_ok :
    (match cyclicOracle 13 w48 blocks48 with
     | some packed => termRowOK 13 w48 blocks48 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row49_ok :
    (match cyclicOracle 13 w49 blocks49 with
     | some packed => termRowOK 13 w49 blocks49 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row50_ok :
    (match cyclicOracle 13 w50 blocks50 with
     | some packed => termRowOK 13 w50 blocks50 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row51_ok :
    (match cyclicOracle 13 w51 blocks51 with
     | some packed => termRowOK 13 w51 blocks51 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row52_ok :
    (match cyclicOracle 13 w52 blocks52 with
     | some packed => termRowOK 13 w52 blocks52 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row53_ok :
    (match cyclicOracle 13 w53 blocks53 with
     | some packed => termRowOK 13 w53 blocks53 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row54_ok :
    (match cyclicOracle 13 w54 blocks54 with
     | some packed => termRowOK 13 w54 blocks54 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row55_ok :
    (match cyclicOracle 13 w55 blocks55 with
     | some packed => termRowOK 13 w55 blocks55 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row56_ok :
    (match cyclicOracle 13 w56 blocks56 with
     | some packed => termRowOK 13 w56 blocks56 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row57_ok :
    (match cyclicOracle 13 w57 blocks57 with
     | some packed => termRowOK 13 w57 blocks57 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row58_ok :
    (match cyclicOracle 13 w58 blocks58 with
     | some packed => termRowOK 13 w58 blocks58 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row59_ok :
    (match cyclicOracle 13 w59 blocks59 with
     | some packed => termRowOK 13 w59 blocks59 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row60_ok :
    (match cyclicOracle 13 w60 blocks60 with
     | some packed => termRowOK 13 w60 blocks60 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row61_ok :
    (match cyclicOracle 13 w61 blocks61 with
     | some packed => termRowOK 13 w61 blocks61 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row62_ok :
    (match cyclicOracle 13 w62 blocks62 with
     | some packed => termRowOK 13 w62 blocks62 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row63_ok :
    (match cyclicOracle 13 w63 blocks63 with
     | some packed => termRowOK 13 w63 blocks63 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row64_ok :
    (match cyclicOracle 13 w64 blocks64 with
     | some packed => termRowOK 13 w64 blocks64 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row65_ok :
    (match cyclicOracle 13 w65 blocks65 with
     | some packed => termRowOK 13 w65 blocks65 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row66_ok :
    (match cyclicOracle 13 w66 blocks66 with
     | some packed => termRowOK 13 w66 blocks66 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row67_ok :
    (match cyclicOracle 13 w67 blocks67 with
     | some packed => termRowOK 13 w67 blocks67 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row68_ok :
    (match cyclicOracle 13 w68 blocks68 with
     | some packed => termRowOK 13 w68 blocks68 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row69_ok :
    (match cyclicOracle 13 w69 blocks69 with
     | some packed => termRowOK 13 w69 blocks69 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row70_ok :
    (match cyclicOracle 13 w70 blocks70 with
     | some packed => termRowOK 13 w70 blocks70 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row71_ok :
    (match cyclicOracle 13 w71 blocks71 with
     | some packed => termRowOK 13 w71 blocks71 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row72_ok :
    (match cyclicOracle 13 w72 blocks72 with
     | some packed => termRowOK 13 w72 blocks72 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row73_ok :
    (match cyclicOracle 13 w73 blocks73 with
     | some packed => termRowOK 13 w73 blocks73 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row74_ok :
    (match cyclicOracle 13 w74 blocks74 with
     | some packed => termRowOK 13 w74 blocks74 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row75_ok :
    (match cyclicOracle 13 w75 blocks75 with
     | some packed => termRowOK 13 w75 blocks75 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row76_ok :
    (match cyclicOracle 13 w76 blocks76 with
     | some packed => termRowOK 13 w76 blocks76 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row77_ok :
    (match cyclicOracle 13 w77 blocks77 with
     | some packed => termRowOK 13 w77 blocks77 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row78_ok :
    (match cyclicOracle 13 w78 blocks78 with
     | some packed => termRowOK 13 w78 blocks78 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row79_ok :
    (match cyclicOracle 13 w79 blocks79 with
     | some packed => termRowOK 13 w79 blocks79 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row80_ok :
    (match cyclicOracle 13 w80 blocks80 with
     | some packed => termRowOK 13 w80 blocks80 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row81_ok :
    (match cyclicOracle 13 w81 blocks81 with
     | some packed => termRowOK 13 w81 blocks81 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row82_ok :
    (match cyclicOracle 13 w82 blocks82 with
     | some packed => termRowOK 13 w82 blocks82 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row83_ok :
    (match cyclicOracle 13 w83 blocks83 with
     | some packed => termRowOK 13 w83 blocks83 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row84_ok :
    (match cyclicOracle 13 w84 blocks84 with
     | some packed => termRowOK 13 w84 blocks84 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row85_ok :
    (match cyclicOracle 13 w85 blocks85 with
     | some packed => termRowOK 13 w85 blocks85 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row86_ok :
    (match cyclicOracle 13 w86 blocks86 with
     | some packed => termRowOK 13 w86 blocks86 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row87_ok :
    (match cyclicOracle 13 w87 blocks87 with
     | some packed => termRowOK 13 w87 blocks87 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row88_ok :
    (match cyclicOracle 13 w88 blocks88 with
     | some packed => termRowOK 13 w88 blocks88 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row89_ok :
    (match cyclicOracle 13 w89 blocks89 with
     | some packed => termRowOK 13 w89 blocks89 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row90_ok :
    (match cyclicOracle 13 w90 blocks90 with
     | some packed => termRowOK 13 w90 blocks90 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row91_ok :
    (match cyclicOracle 13 w91 blocks91 with
     | some packed => termRowOK 13 w91 blocks91 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row92_ok :
    (match cyclicOracle 13 w92 blocks92 with
     | some packed => termRowOK 13 w92 blocks92 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row93_ok :
    (match cyclicOracle 13 w93 blocks93 with
     | some packed => termRowOK 13 w93 blocks93 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row94_ok :
    (match cyclicOracle 13 w94 blocks94 with
     | some packed => termRowOK 13 w94 blocks94 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row95_ok :
    (match cyclicOracle 13 w95 blocks95 with
     | some packed => termRowOK 13 w95 blocks95 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row96_ok :
    (match cyclicOracle 13 w96 blocks96 with
     | some packed => termRowOK 13 w96 blocks96 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row97_ok :
    (match cyclicOracle 13 w97 blocks97 with
     | some packed => termRowOK 13 w97 blocks97 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row98_ok :
    (match cyclicOracle 13 w98 blocks98 with
     | some packed => termRowOK 13 w98 blocks98 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row99_ok :
    (match cyclicOracle 13 w99 blocks99 with
     | some packed => termRowOK 13 w99 blocks99 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row100_ok :
    (match cyclicOracle 13 w100 blocks100 with
     | some packed => termRowOK 13 w100 blocks100 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row101_ok :
    (match cyclicOracle 13 w101 blocks101 with
     | some packed => termRowOK 13 w101 blocks101 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row102_ok :
    (match cyclicOracle 13 w102 blocks102 with
     | some packed => termRowOK 13 w102 blocks102 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row103_ok :
    (match cyclicOracle 13 w103 blocks103 with
     | some packed => termRowOK 13 w103 blocks103 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row104_ok :
    (match cyclicOracle 13 w104 blocks104 with
     | some packed => termRowOK 13 w104 blocks104 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row105_ok :
    (match cyclicOracle 13 w105 blocks105 with
     | some packed => termRowOK 13 w105 blocks105 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row106_ok :
    (match cyclicOracle 13 w106 blocks106 with
     | some packed => termRowOK 13 w106 blocks106 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row107_ok :
    (match cyclicOracle 13 w107 blocks107 with
     | some packed => termRowOK 13 w107 blocks107 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row108_ok :
    (match cyclicOracle 13 w108 blocks108 with
     | some packed => termRowOK 13 w108 blocks108 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row109_ok :
    (match cyclicOracle 13 w109 blocks109 with
     | some packed => termRowOK 13 w109 blocks109 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row110_ok :
    (match cyclicOracle 13 w110 blocks110 with
     | some packed => termRowOK 13 w110 blocks110 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row111_ok :
    (match cyclicOracle 13 w111 blocks111 with
     | some packed => termRowOK 13 w111 blocks111 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row112_ok :
    (match cyclicOracle 13 w112 blocks112 with
     | some packed => termRowOK 13 w112 blocks112 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row113_ok :
    (match cyclicOracle 13 w113 blocks113 with
     | some packed => termRowOK 13 w113 blocks113 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row114_ok :
    (match cyclicOracle 13 w114 blocks114 with
     | some packed => termRowOK 13 w114 blocks114 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row115_ok :
    (match cyclicOracle 13 w115 blocks115 with
     | some packed => termRowOK 13 w115 blocks115 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row116_ok :
    (match cyclicOracle 13 w116 blocks116 with
     | some packed => termRowOK 13 w116 blocks116 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row117_ok :
    (match cyclicOracle 13 w117 blocks117 with
     | some packed => termRowOK 13 w117 blocks117 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row118_ok :
    (match cyclicOracle 13 w118 blocks118 with
     | some packed => termRowOK 13 w118 blocks118 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row119_ok :
    (match cyclicOracle 13 w119 blocks119 with
     | some packed => termRowOK 13 w119 blocks119 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row120_ok :
    (match cyclicOracle 13 w120 blocks120 with
     | some packed => termRowOK 13 w120 blocks120 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row121_ok :
    (match cyclicOracle 13 w121 blocks121 with
     | some packed => termRowOK 13 w121 blocks121 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row122_ok :
    (match cyclicOracle 13 w122 blocks122 with
     | some packed => termRowOK 13 w122 blocks122 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row123_ok :
    (match cyclicOracle 13 w123 blocks123 with
     | some packed => termRowOK 13 w123 blocks123 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row124_ok :
    (match cyclicOracle 13 w124 blocks124 with
     | some packed => termRowOK 13 w124 blocks124 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row125_ok :
    (match cyclicOracle 13 w125 blocks125 with
     | some packed => termRowOK 13 w125 blocks125 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row126_ok :
    (match cyclicOracle 13 w126 blocks126 with
     | some packed => termRowOK 13 w126 blocks126 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row127_ok :
    (match cyclicOracle 13 w127 blocks127 with
     | some packed => termRowOK 13 w127 blocks127 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row128_ok :
    (match cyclicOracle 13 w128 blocks128 with
     | some packed => termRowOK 13 w128 blocks128 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row129_ok :
    (match cyclicOracle 13 w129 blocks129 with
     | some packed => termRowOK 13 w129 blocks129 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row130_ok :
    (match cyclicOracle 13 w130 blocks130 with
     | some packed => termRowOK 13 w130 blocks130 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row131_ok :
    (match cyclicOracle 13 w131 blocks131 with
     | some packed => termRowOK 13 w131 blocks131 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row132_ok :
    (match cyclicOracle 13 w132 blocks132 with
     | some packed => termRowOK 13 w132 blocks132 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row133_ok :
    (match cyclicOracle 13 w133 blocks133 with
     | some packed => termRowOK 13 w133 blocks133 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row134_ok :
    (match cyclicOracle 13 w134 blocks134 with
     | some packed => termRowOK 13 w134 blocks134 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row135_ok :
    (match cyclicOracle 13 w135 blocks135 with
     | some packed => termRowOK 13 w135 blocks135 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row136_ok :
    (match cyclicOracle 13 w136 blocks136 with
     | some packed => termRowOK 13 w136 blocks136 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row137_ok :
    (match cyclicOracle 13 w137 blocks137 with
     | some packed => termRowOK 13 w137 blocks137 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row138_ok :
    (match cyclicOracle 13 w138 blocks138 with
     | some packed => termRowOK 13 w138 blocks138 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row139_ok :
    (match cyclicOracle 13 w139 blocks139 with
     | some packed => termRowOK 13 w139 blocks139 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row140_ok :
    (match cyclicOracle 13 w140 blocks140 with
     | some packed => termRowOK 13 w140 blocks140 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row141_ok :
    (match cyclicOracle 13 w141 blocks141 with
     | some packed => termRowOK 13 w141 blocks141 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row142_ok :
    (match cyclicOracle 13 w142 blocks142 with
     | some packed => termRowOK 13 w142 blocks142 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row143_ok :
    (match cyclicOracle 13 w143 blocks143 with
     | some packed => termRowOK 13 w143 blocks143 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row144_ok :
    (match cyclicOracle 13 w144 blocks144 with
     | some packed => termRowOK 13 w144 blocks144 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row145_ok :
    (match cyclicOracle 13 w145 blocks145 with
     | some packed => termRowOK 13 w145 blocks145 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row146_ok :
    (match cyclicOracle 13 w146 blocks146 with
     | some packed => termRowOK 13 w146 blocks146 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row147_ok :
    (match cyclicOracle 13 w147 blocks147 with
     | some packed => termRowOK 13 w147 blocks147 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row148_ok :
    (match cyclicOracle 13 w148 blocks148 with
     | some packed => termRowOK 13 w148 blocks148 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row149_ok :
    (match cyclicOracle 13 w149 blocks149 with
     | some packed => termRowOK 13 w149 blocks149 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row150_ok :
    (match cyclicOracle 13 w150 blocks150 with
     | some packed => termRowOK 13 w150 blocks150 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row151_ok :
    (match cyclicOracle 13 w151 blocks151 with
     | some packed => termRowOK 13 w151 blocks151 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row152_ok :
    (match cyclicOracle 13 w152 blocks152 with
     | some packed => termRowOK 13 w152 blocks152 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row153_ok :
    (match cyclicOracle 13 w153 blocks153 with
     | some packed => termRowOK 13 w153 blocks153 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row154_ok :
    (match cyclicOracle 13 w154 blocks154 with
     | some packed => termRowOK 13 w154 blocks154 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row155_ok :
    (match cyclicOracle 13 w155 blocks155 with
     | some packed => termRowOK 13 w155 blocks155 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row156_ok :
    (match cyclicOracle 13 w156 blocks156 with
     | some packed => termRowOK 13 w156 blocks156 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row157_ok :
    (match cyclicOracle 13 w157 blocks157 with
     | some packed => termRowOK 13 w157 blocks157 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row158_ok :
    (match cyclicOracle 13 w158 blocks158 with
     | some packed => termRowOK 13 w158 blocks158 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row159_ok :
    (match cyclicOracle 13 w159 blocks159 with
     | some packed => termRowOK 13 w159 blocks159 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row160_ok :
    (match cyclicOracle 13 w160 blocks160 with
     | some packed => termRowOK 13 w160 blocks160 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row161_ok :
    (match cyclicOracle 13 w161 blocks161 with
     | some packed => termRowOK 13 w161 blocks161 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row162_ok :
    (match cyclicOracle 13 w162 blocks162 with
     | some packed => termRowOK 13 w162 blocks162 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row163_ok :
    (match cyclicOracle 13 w163 blocks163 with
     | some packed => termRowOK 13 w163 blocks163 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row164_ok :
    (match cyclicOracle 13 w164 blocks164 with
     | some packed => termRowOK 13 w164 blocks164 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row165_ok :
    (match cyclicOracle 13 w165 blocks165 with
     | some packed => termRowOK 13 w165 blocks165 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row166_ok :
    (match cyclicOracle 13 w166 blocks166 with
     | some packed => termRowOK 13 w166 blocks166 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row167_ok :
    (match cyclicOracle 13 w167 blocks167 with
     | some packed => termRowOK 13 w167 blocks167 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row168_ok :
    (match cyclicOracle 13 w168 blocks168 with
     | some packed => termRowOK 13 w168 blocks168 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row169_ok :
    (match cyclicOracle 13 w169 blocks169 with
     | some packed => termRowOK 13 w169 blocks169 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row170_ok :
    (match cyclicOracle 13 w170 blocks170 with
     | some packed => termRowOK 13 w170 blocks170 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row171_ok :
    (match cyclicOracle 13 w171 blocks171 with
     | some packed => termRowOK 13 w171 blocks171 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row172_ok :
    (match cyclicOracle 13 w172 blocks172 with
     | some packed => termRowOK 13 w172 blocks172 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row173_ok :
    (match cyclicOracle 13 w173 blocks173 with
     | some packed => termRowOK 13 w173 blocks173 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row174_ok :
    (match cyclicOracle 13 w174 blocks174 with
     | some packed => termRowOK 13 w174 blocks174 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row175_ok :
    (match cyclicOracle 13 w175 blocks175 with
     | some packed => termRowOK 13 w175 blocks175 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row176_ok :
    (match cyclicOracle 13 w176 blocks176 with
     | some packed => termRowOK 13 w176 blocks176 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row177_ok :
    (match cyclicOracle 13 w177 blocks177 with
     | some packed => termRowOK 13 w177 blocks177 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row178_ok :
    (match cyclicOracle 13 w178 blocks178 with
     | some packed => termRowOK 13 w178 blocks178 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row179_ok :
    (match cyclicOracle 13 w179 blocks179 with
     | some packed => termRowOK 13 w179 blocks179 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row180_ok :
    (match cyclicOracle 13 w180 blocks180 with
     | some packed => termRowOK 13 w180 blocks180 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row181_ok :
    (match cyclicOracle 13 w181 blocks181 with
     | some packed => termRowOK 13 w181 blocks181 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row182_ok :
    (match cyclicOracle 13 w182 blocks182 with
     | some packed => termRowOK 13 w182 blocks182 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row183_ok :
    (match cyclicOracle 13 w183 blocks183 with
     | some packed => termRowOK 13 w183 blocks183 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row184_ok :
    (match cyclicOracle 13 w184 blocks184 with
     | some packed => termRowOK 13 w184 blocks184 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row185_ok :
    (match cyclicOracle 13 w185 blocks185 with
     | some packed => termRowOK 13 w185 blocks185 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row186_ok :
    (match cyclicOracle 13 w186 blocks186 with
     | some packed => termRowOK 13 w186 blocks186 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row187_ok :
    (match cyclicOracle 13 w187 blocks187 with
     | some packed => termRowOK 13 w187 blocks187 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row188_ok :
    (match cyclicOracle 13 w188 blocks188 with
     | some packed => termRowOK 13 w188 blocks188 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row189_ok :
    (match cyclicOracle 13 w189 blocks189 with
     | some packed => termRowOK 13 w189 blocks189 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row190_ok :
    (match cyclicOracle 13 w190 blocks190 with
     | some packed => termRowOK 13 w190 blocks190 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row191_ok :
    (match cyclicOracle 13 w191 blocks191 with
     | some packed => termRowOK 13 w191 blocks191 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row192_ok :
    (match cyclicOracle 13 w192 blocks192 with
     | some packed => termRowOK 13 w192 blocks192 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row193_ok :
    (match cyclicOracle 13 w193 blocks193 with
     | some packed => termRowOK 13 w193 blocks193 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row194_ok :
    (match cyclicOracle 13 w194 blocks194 with
     | some packed => termRowOK 13 w194 blocks194 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row195_ok :
    (match cyclicOracle 13 w195 blocks195 with
     | some packed => termRowOK 13 w195 blocks195 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row196_ok :
    (match cyclicOracle 13 w196 blocks196 with
     | some packed => termRowOK 13 w196 blocks196 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row197_ok :
    (match cyclicOracle 13 w197 blocks197 with
     | some packed => termRowOK 13 w197 blocks197 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row198_ok :
    (match cyclicOracle 13 w198 blocks198 with
     | some packed => termRowOK 13 w198 blocks198 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row199_ok :
    (match cyclicOracle 13 w199 blocks199 with
     | some packed => termRowOK 13 w199 blocks199 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row200_ok :
    (match cyclicOracle 13 w200 blocks200 with
     | some packed => termRowOK 13 w200 blocks200 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row201_ok :
    (match cyclicOracle 13 w201 blocks201 with
     | some packed => termRowOK 13 w201 blocks201 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row202_ok :
    (match cyclicOracle 13 w202 blocks202 with
     | some packed => termRowOK 13 w202 blocks202 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row203_ok :
    (match cyclicOracle 13 w203 blocks203 with
     | some packed => termRowOK 13 w203 blocks203 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row204_ok :
    (match cyclicOracle 13 w204 blocks204 with
     | some packed => termRowOK 13 w204 blocks204 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row205_ok :
    (match cyclicOracle 13 w205 blocks205 with
     | some packed => termRowOK 13 w205 blocks205 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row206_ok :
    (match cyclicOracle 13 w206 blocks206 with
     | some packed => termRowOK 13 w206 blocks206 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row207_ok :
    (match cyclicOracle 13 w207 blocks207 with
     | some packed => termRowOK 13 w207 blocks207 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row208_ok :
    (match cyclicOracle 13 w208 blocks208 with
     | some packed => termRowOK 13 w208 blocks208 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row209_ok :
    (match cyclicOracle 13 w209 blocks209 with
     | some packed => termRowOK 13 w209 blocks209 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row210_ok :
    (match cyclicOracle 13 w210 blocks210 with
     | some packed => termRowOK 13 w210 blocks210 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row211_ok :
    (match cyclicOracle 13 w211 blocks211 with
     | some packed => termRowOK 13 w211 blocks211 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row212_ok :
    (match cyclicOracle 13 w212 blocks212 with
     | some packed => termRowOK 13 w212 blocks212 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row213_ok :
    (match cyclicOracle 13 w213 blocks213 with
     | some packed => termRowOK 13 w213 blocks213 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row214_ok :
    (match cyclicOracle 13 w214 blocks214 with
     | some packed => termRowOK 13 w214 blocks214 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row215_ok :
    (match cyclicOracle 13 w215 blocks215 with
     | some packed => termRowOK 13 w215 blocks215 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row216_ok :
    (match cyclicOracle 13 w216 blocks216 with
     | some packed => termRowOK 13 w216 blocks216 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row217_ok :
    (match cyclicOracle 13 w217 blocks217 with
     | some packed => termRowOK 13 w217 blocks217 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row218_ok :
    (match cyclicOracle 13 w218 blocks218 with
     | some packed => termRowOK 13 w218 blocks218 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row219_ok :
    (match cyclicOracle 13 w219 blocks219 with
     | some packed => termRowOK 13 w219 blocks219 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row220_ok :
    (match cyclicOracle 13 w220 blocks220 with
     | some packed => termRowOK 13 w220 blocks220 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row221_ok :
    (match cyclicOracle 13 w221 blocks221 with
     | some packed => termRowOK 13 w221 blocks221 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row222_ok :
    (match cyclicOracle 13 w222 blocks222 with
     | some packed => termRowOK 13 w222 blocks222 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row223_ok :
    (match cyclicOracle 13 w223 blocks223 with
     | some packed => termRowOK 13 w223 blocks223 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row224_ok :
    (match cyclicOracle 13 w224 blocks224 with
     | some packed => termRowOK 13 w224 blocks224 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row225_ok :
    (match cyclicOracle 13 w225 blocks225 with
     | some packed => termRowOK 13 w225 blocks225 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row226_ok :
    (match cyclicOracle 13 w226 blocks226 with
     | some packed => termRowOK 13 w226 blocks226 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row227_ok :
    (match cyclicOracle 13 w227 blocks227 with
     | some packed => termRowOK 13 w227 blocks227 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row228_ok :
    (match cyclicOracle 13 w228 blocks228 with
     | some packed => termRowOK 13 w228 blocks228 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row229_ok :
    (match cyclicOracle 13 w229 blocks229 with
     | some packed => termRowOK 13 w229 blocks229 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row230_ok :
    (match cyclicOracle 13 w230 blocks230 with
     | some packed => termRowOK 13 w230 blocks230 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row231_ok :
    (match cyclicOracle 13 w231 blocks231 with
     | some packed => termRowOK 13 w231 blocks231 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row232_ok :
    (match cyclicOracle 13 w232 blocks232 with
     | some packed => termRowOK 13 w232 blocks232 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row233_ok :
    (match cyclicOracle 13 w233 blocks233 with
     | some packed => termRowOK 13 w233 blocks233 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row234_ok :
    (match cyclicOracle 13 w234 blocks234 with
     | some packed => termRowOK 13 w234 blocks234 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row235_ok :
    (match cyclicOracle 13 w235 blocks235 with
     | some packed => termRowOK 13 w235 blocks235 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row236_ok :
    (match cyclicOracle 13 w236 blocks236 with
     | some packed => termRowOK 13 w236 blocks236 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row237_ok :
    (match cyclicOracle 13 w237 blocks237 with
     | some packed => termRowOK 13 w237 blocks237 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row238_ok :
    (match cyclicOracle 13 w238 blocks238 with
     | some packed => termRowOK 13 w238 blocks238 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row239_ok :
    (match cyclicOracle 13 w239 blocks239 with
     | some packed => termRowOK 13 w239 blocks239 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row240_ok :
    (match cyclicOracle 13 w240 blocks240 with
     | some packed => termRowOK 13 w240 blocks240 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row241_ok :
    (match cyclicOracle 13 w241 blocks241 with
     | some packed => termRowOK 13 w241 blocks241 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row242_ok :
    (match cyclicOracle 13 w242 blocks242 with
     | some packed => termRowOK 13 w242 blocks242 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row243_ok :
    (match cyclicOracle 13 w243 blocks243 with
     | some packed => termRowOK 13 w243 blocks243 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row244_ok :
    (match cyclicOracle 13 w244 blocks244 with
     | some packed => termRowOK 13 w244 blocks244 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row245_ok :
    (match cyclicOracle 13 w245 blocks245 with
     | some packed => termRowOK 13 w245 blocks245 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row246_ok :
    (match cyclicOracle 13 w246 blocks246 with
     | some packed => termRowOK 13 w246 blocks246 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row247_ok :
    (match cyclicOracle 13 w247 blocks247 with
     | some packed => termRowOK 13 w247 blocks247 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row248_ok :
    (match cyclicOracle 13 w248 blocks248 with
     | some packed => termRowOK 13 w248 blocks248 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row249_ok :
    (match cyclicOracle 13 w249 blocks249 with
     | some packed => termRowOK 13 w249 blocks249 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row250_ok :
    (match cyclicOracle 13 w250 blocks250 with
     | some packed => termRowOK 13 w250 blocks250 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row251_ok :
    (match cyclicOracle 13 w251 blocks251 with
     | some packed => termRowOK 13 w251 blocks251 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row252_ok :
    (match cyclicOracle 13 w252 blocks252 with
     | some packed => termRowOK 13 w252 blocks252 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row253_ok :
    (match cyclicOracle 13 w253 blocks253 with
     | some packed => termRowOK 13 w253 blocks253 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row254_ok :
    (match cyclicOracle 13 w254 blocks254 with
     | some packed => termRowOK 13 w254 blocks254 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row255_ok :
    (match cyclicOracle 13 w255 blocks255 with
     | some packed => termRowOK 13 w255 blocks255 packed
     | none => false) = true := by
  decide +kernel

#print axioms cyclic_row255_ok