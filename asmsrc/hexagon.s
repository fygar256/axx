; hexagon.s -- hexagon.axx の抜粋の試験（mktest.py が作り、ファイル全体を llvm-mc 19 と照合済み）。
; 命令表から満遍なく選んだ行と、パケット・endloop・new-value・定数拡張子・擬似命令の行。
; llvm-mc の { a; b } は a !! b、:endloop0 はパケットの頭の endloop0、コンパウンドの ; は \;。
; 分岐の的はその行のラベルからの距離で書く（数を書くと axx は番地として読む）。
H0: r21 = abs(r23)
H1: r2 = abs(r9)
H2: r10 = add(r10.h,r4.h):sat:<<16
H3: fp = add(r8.h,r10.h):sat:<<16
H4: r22 = add(r20,#26133)
H5: r25 = add(r3,#-32768)
H6: r10 = and(r10,#60)
H7: r31 = and(r25,#-512)
H8: r9:8 = combine(#-18,#114)
H9: r17:16 = combine(#-128,#-128)
H10: r31 = minu(r26,r18)
H11: r16 = minu(r10,r18)
H12: r14 = or(r27,r9)
H13: r30 = or(r14,r23)
H14: p0 = and(p0,p1) !! if (p0.new) r29 = add(r4,#-12)
H15: p3 = and(p0,p1) !! if (p3.new) fp = add(r7,#-128)
H16: p2 = and(p0,p1) !! if (!p2.new) r14 = or(r0,r26)
H17: p0 = and(p0,p1) !! if (!p0.new) r18 = or(fp,r3)
H18: p3 = and(p0,p1) !! if (!p3.new) r4 = xor(r30,r16)
H19: p0 = and(p0,p1) !! if (!p0.new) r13 = xor(r6,r7)
H20: r9 = satuh(r30)
H21: r20 = satuh(r10)
H22: r17 = sub(r0.l,r6.h):sat:<<16
H23: r16 = sub(r14.l,r0.h):sat:<<16
H24: r30 = sub(lr,r5):sat
H25: r31 = sub(r17,r8):sat
H26: r5 = vsubh(fp,r10):sat
H27: r1 = vsubh(r27,r7):sat
H28: if (!p1) r19 = r16
H29: if (!p0) r11 = r31
H30: if (p1) r5:4 = r15:14
H31: if (p1) r9:8 = r7:6
H32: r15:14 = vabsw(r31:30)
H33: r9:8 = vabsw(r7:6)
H34: r21:20 = vaddw(r1:0,r21:20)
H35: r11:10 = vaddw(r11:10,r19:18)
H36: r3:2 = vavguh(r25:24,r23:22):rnd
H37: r29:28 = vavguh(r29:28,r19:18):rnd
H38: p0 = vcmph.eq(r13:12,r3:2)
H39: p1 = vcmph.eq(r5:4,r27:26)
H40: r31:30 = vmaxh(r27:26,r11:10)
H41: r31:30 = vmaxh(r23:22,r1:0)
H42: r21:20 = vminuh(r23:22,r3:2)
H43: r23:22 = vminuh(r25:24,r15:14)
H44: r17:16 = vnavgw(r7:6,r27:26):rnd:sat
H45: r1:0 = vnavgw(r3:2,r3:2):rnd:sat
H46: r17:16 = vsubub(r3:2,r11:10)
H47: r1:0 = vsubub(r31:30,r9:8)
H48: r29 = zxth(r23)
H49: r13 = zxth(r20)
H50: p0 = boundscheck(r17:16,r3:2):raw:lo
H51: p3 = boundscheck(r1:0,r17:16):raw:lo
H52: p3 = cmph.eq(r20,#-43)
H53: p3 = cmph.eq(r12,#-128)
H54: r21 = cround(r9,#17)
H55: r14 = cround(sp,#0)
H56: p2 = and(p0,p1) !! if (p2.new) lr = aslh(r28)
H57: p3 = and(p0,p1) !! if (p3.new) r4 = aslh(r18)
H58: p0 = and(p0,p1) !! if (p0.new) r9 = sxtb(r5)
H59: p2 = and(p0,p1) !! if (p2.new) r15 = sxtb(r8)
H60: p0 = and(p0,p1) !! if (p0.new) r9 = zxtb(r11)
H61: p0 = and(p0,p1) !! if (p0.new) r24 = zxtb(r16)
H62: r6 = !cmp.eq(r12,#-33)
H63: r4 = !cmp.eq(r6,#-128)
H64: p2 = tlbmatch(r3:2,r13)
H65: p0 = tlbmatch(r23:22,r13)
H66: p0 = vcmph.gtu(r17:16,#5)
H67: p0 = vcmph.gtu(r29:28,#0)
H68: r15:14 = vrminh(r19:18,sp)
H69: r17:16 = vrminh(r29:28,r10)
H70: r15 = clip(r11,#19)
H71: r24 = clip(r7,#0)
H72: p2 = bitsclr(sp,r17)
H73: p1 = bitsclr(r17,sp)
H74: if (p1) r6 = #715
H75: if (p1) r15 = #-2048
H76: p2 = cmp.gt(r27,r16)
H77: p3 = cmp.gt(r0,r23)
H78: r27:26 = mask(p0)
H79: r7:6 = mask(p1)
H80: p1 = p3
H81: p1 = p1
H82: p1 = and(p0,and(p3,!p2))
H83: p1 = and(p2,and(p1,!p1))
H84: p0 = !cmp.eq(r14,#-201)
H85: p2 = !cmp.eq(r18,#-512)
H86: p3 = or(p1,or(p0,p2))
H87: p3 = or(p2,or(p3,p3))
H88: r31:30 = convert_df2ud(r1:0):chop
H89: r1:0 = convert_df2ud(r21:20):chop
H90: r7:6 = convert_sf2ud(r15)
H91: r23:22 = convert_sf2ud(r8)
H92: r11:10 = convert_uw2df(r6)
H93: r25:24 = convert_uw2df(r25)
H94: p3 = dfcmp.gt(r11:10,r3:2)
H95: p2 = dfcmp.gt(r21:20,r3:2)
H96: r19:18 += dfmpylh(r3:2,r19:18)
H97: r19:18 += dfmpylh(r25:24,r27:26)
H98: p1 = sfcmp.uo(r2,sp)
H99: p2 = sfcmp.uo(r31,r2)
H100: r9 -= sfmpy(r23,r8):lib
H101: r0 -= sfmpy(r17,r8):lib
H102: r0 = sfsub(r4,r4)
H103: r3 = sfsub(r2,fp)
H104: if (!p3) callr r30
H105: if (!p1) callr r23
H106: p1 = and(p0,p1) !! if (!p1.new) jump:t H106-1660
H107: p2 = and(p0,p1) !! if (!p2.new) jump:t H107-65536
H108: if (r0>=#0) jump:nt H108+7476
H109: if (r31>=#0) jump:nt H109-16384
H110: if (p2) jumpr lr
H111: if (p1) jumpr r8
H112: p1 = and(p0,p1) !! if (p1.new) jump:nt H112+57136
H113: p2 = and(p0,p1) !! if (p2.new) jump:nt H113-65536
H114: p3 = sp1loop0(H114-248,#459)
H115: p3 = sp1loop0(H115-256,#0)
H116: trap1(r23,#151)
H117: trap1(r28,#0)
H118: p1 = and(p0,p1) !! p1 = cmp.eq(r1,r17)\; if (!p1.new) jump:t H118+120
H119: p1 = and(p0,p1) !! p1 = cmp.eq(r3,r6)\; if (!p1.new) jump:t H119-1024
H120: r0 = add(r0,r0) !! if (!cmp.eq(r0.new,#30)) jump:t H120-324
H121: r25 = add(r0,r0) !! if (!cmp.eq(r25.new,#0)) jump:t H121-1024
H122: p0 = and(p0,p1) !! p0 = cmp.eq(r17,#11)\; if (p0.new) jump:t H122+88
H123: p0 = and(p0,p1) !! p0 = cmp.eq(r3,#0)\; if (p0.new) jump:t H123-1024
H124: p1 = and(p0,p1) !! p1 = cmp.eq(r1,#-1)\; if (!p1.new) jump:t H124+952
H125: p1 = and(p0,p1) !! p1 = cmp.eq(r18,#-1)\; if (!p1.new) jump:t H125-1024
H126: r12 = add(r0,r0) !! if (!cmp.gt(r12.new,sp)) jump:t H126-336
H127: r14 = add(r0,r0) !! if (!cmp.gt(r14.new,r3)) jump:t H127-1024
H128: p0 = and(p0,p1) !! p0 = cmp.gt(r5,r4)\; if (p0.new) jump:t H128+1012
H129: p0 = and(p0,p1) !! p0 = cmp.gt(r7,r2)\; if (p0.new) jump:t H129-1024
H130: p1 = and(p0,p1) !! p1 = cmp.gt(r4,#26)\; if (!p1.new) jump:t H130+404
H131: p1 = and(p0,p1) !! p1 = cmp.gt(r4,#0)\; if (!p1.new) jump:t H131-1024
H132: r21 = add(r0,r0) !! if (!cmp.gt(r21.new,#-1)) jump:t H132-596
H133: r7 = add(r0,r0) !! if (!cmp.gt(r7.new,#-1)) jump:t H133-1024
H134: p0 = and(p0,p1) !! p0 = cmp.gt(r4,#-1)\; if (p0.new) jump:t H134-540
H135: p0 = and(p0,p1) !! p0 = cmp.gt(r7,#-1)\; if (p0.new) jump:t H135-1024
H136: p1 = and(p0,p1) !! p1 = cmp.gtu(r21,r4)\; if (!p1.new) jump:t H136-252
H137: p1 = and(p0,p1) !! p1 = cmp.gtu(r5,r1)\; if (!p1.new) jump:t H137-1024
H138: r8 = add(r0,r0) !! if (!cmp.gtu(r8.new,#13)) jump:t H138+88
H139: r19 = add(r0,r0) !! if (!cmp.gtu(r19.new,#0)) jump:t H139-1024
H140: p0 = and(p0,p1) !! p0 = cmp.gtu(r17,#20)\; if (p0.new) jump:t H140+728
H141: p0 = and(p0,p1) !! p0 = cmp.gtu(r3,#0)\; if (p0.new) jump:t H141-1024
H142: r7 = add(r0,r0) !! if (!cmp.gtu(r11,r7.new)) jump:t H142-644
H143: r14 = add(r0,r0) !! if (!cmp.gtu(r1,r14.new)) jump:t H143-1024
H144: p0 = and(p0,p1) !! p0 = tstbit(r0,#0)\; if (!p0.new) jump:nt H144+280
H145: p0 = and(p0,p1) !! p0 = tstbit(r20,#0)\; if (!p0.new) jump:nt H145-1024
H146: p1 = and(p0,p1) !! p1 = tstbit(r5,#0)\; if (p1.new) jump:nt H146-908
H147: p1 = and(p0,p1) !! p1 = tstbit(r6,#0)\; if (p1.new) jump:nt H147-1024
H148: r5:4 = memb_fifo(r8++m0)
H149: r27:26 = memb_fifo(r20++m1)
H150: r1:0 = memh_fifo(r11)
H151: r31:30 = memh_fifo(r17)
H152: r19:18 = membh(r30+#3080)
H153: r25:24 = membh(r17+#-4096)
H154: r5 = memubh(r21++m1:brev)
H155: r27 = memubh(r17++m1:brev)
H156: r11:10 = memubh(r22++#20:circ(m1))
H157: r31:30 = memubh(r7++#-32:circ(m1))
H158: r10 = memb(r30++I:circ(m1))
H159: r4 = memb(r17++I:circ(m1))
H160: r13:12 = memd(r24++I:circ(m0))
H161: r9:8 = memd(r29++I:circ(m1))
H162: r13 = memh(r14++I:circ(m0))
H163: r0 = memh(r2++I:circ(m0))
H164: r17 = memw(r3++I:circ(m0))
H165: r30 = memw(r23++I:circ(m1))
H166: r10 = memub(r19++I:circ(m0))
H167: sp = memub(r4++I:circ(m1))
H168: r10 = memuh(r18++I:circ(m1))
H169: r14 = memuh(sp++I:circ(m0))
H170: if (!p1) r8 = memb(r19++#-3)
H171: if (!p1) r20 = memb(r19++#-8)
H172: p1 = and(p0,p1) !! if (p1.new) r10 = memb(r30+#27)
H173: p3 = and(p0,p1) !! if (p3.new) r13 = memb(r11+#0)
H174: p0 = and(p0,p1) !! if (!p0.new) r17:16 = memd(r13)
H175: p3 = and(p0,p1) !! if (!p3.new) r17:16 = memd(r24)
H176: if (!p0) lr = memh(sp++#2)
H177: if (!p1) r21 = memh(r3++#-16)
H178: p2 = and(p0,p1) !! if (p2.new) fp = memh(r20+#52)
H179: p0 = and(p0,p1) !! if (p0.new) r26 = memh(r5+#0)
H180: p1 = and(p0,p1) !! if (!p1.new) r25 = memw(r4)
H181: p1 = and(p0,p1) !! if (!p1.new) r25 = memw(r13)
H182: if (!p0) r3 = memub(r26++#3)
H183: if (!p2) r28 = memub(r1++#-8)
H184: p1 = and(p0,p1) !! if (p1.new) lr = memub(r26+#38)
H185: p2 = and(p0,p1) !! if (p2.new) r3 = memub(r12+#0)
H186: p1 = and(p0,p1) !! if (!p1.new) r25 = memuh(r1)
H187: p3 = and(p0,p1) !! if (!p3.new) r15 = memuh(r21)
H188: memb(r29) += r30
H189: memb(r24) += r30
H190: memh(r5) &= r9
H191: memh(r29) &= r28
H192: memw(r11) += #20
H193: memw(r17) += #0
H194: memb(fp) = setbit(#30)
H195: memb(r14) = setbit(#0)
H196: memh(r2) -= #16
H197: memh(r3) -= #0
H198: r14 = membh(r10<<#1+#32)
H199: r10 = membh(r13<<#0+#0)
H200: r27:26 = memd_locked(r28)
H201: r23:22 = memd_locked(r18)
H202: r30 = memh(r4+r28<<#2)
H203: lr = memh(r25+r26<<#0)
H204: r13 = memuh(r20=#54)
H205: r8 = memuh(r28=#0)
H206: memw(r18+#148) |= r19
H207: memw(r21+#0) |= r19
H208: p3 = and(p0,p1) !! if (p3.new) r13 = memb(#2)
H209: p0 = and(p0,p1) !! if (p0.new) r9 = memb(#0)
H210: p3 = and(p0,p1) !! if (p3.new) r3:2 = memd(#49)
H211: p0 = and(p0,p1) !! if (p0.new) r29:28 = memd(#0)
H212: p2 = and(p0,p1) !! if (p2.new) r25 = memh(#1)
H213: p0 = and(p0,p1) !! if (p0.new) r9 = memh(#0)
H214: p3 = and(p0,p1) !! if (p3.new) r7 = memw(#23)
H215: p2 = and(p0,p1) !! if (p2.new) r2 = memw(#0)
H216: p1 = and(p0,p1) !! if (p1.new) r7 = memub(#10)
H217: p3 = and(p0,p1) !! if (p3.new) r29 = memub(#0)
H218: p1 = and(p0,p1) !! if (p1.new) r3 = memuh(#42)
H219: p1 = and(p0,p1) !! if (p1.new) r20 = memuh(#0)
H220: p3 = and(p0,p1) !! if (!p3.new) dealloc_return:t
H221: memb(r18) -= r24
H222: memb(r7) -= r19
H223: r17 += add(r6,r22)
H224: r20 += add(r23,r26)
H225: r15:14 = cmpyi(r13,r15)
H226: r29:28 = cmpyi(r27,r28)
H227: r25:24 = cmpy(r16,r26*):sat
H228: r29:28 = cmpy(sp,r3*):sat
H229: r9 = mpy(r26,r27):rnd
H230: r18 = mpy(r25,r4):rnd
H231: r26 = mpy(r16,r27.l):<<1:sat
H232: r24 = mpy(r3,r28.l):<<1:sat
H233: r17:16 += vmpyweh(r7:6,r29:28):rnd:sat
H234: r17:16 += vmpyweh(r27:26,r13:12):rnd:sat
H235: r29:28 += vmpyweuh(r15:14,r3:2):rnd:sat
H236: r17:16 += vmpyweuh(r29:28,r25:24):rnd:sat
H237: r13:12 = vmpyweh(r13:12,r31:30):rnd:sat
H238: r27:26 = vmpyweh(r7:6,r5:4):rnd:sat
H239: r1:0 = vmpyweuh(r27:26,r27:26):rnd:sat
H240: r25:24 = vmpyweuh(r7:6,r21:20):rnd:sat
H241: fp += mpy(r12.h,r17.l):<<1
H242: r0 += mpy(r21.h,r31.l):<<1
H243: r11 += mpy(r30.h,r18.l):<<1:sat
H244: r24 += mpy(r19.h,r14.l):<<1:sat
H245: r30 = mpy(r7.h,r15.l):<<1
H246: r3 = mpy(r28.h,r25.l):<<1
H247: r9 -= mpy(sp.h,r24.l):<<1
H248: r4 -= mpy(r16.h,r2.l):<<1
H249: r26 -= mpy(r18.h,r3.l):<<1:sat
H250: r5 -= mpy(r26.h,r0.l):<<1:sat
H251: r15 = mpy(r23.h,r12.l):<<1:rnd
H252: r15 = mpy(r9.h,r6.l):<<1:rnd
H253: r1 = mpy(r15.h,sp.l):<<1:sat
H254: r28 = mpy(fp.h,r10.l):<<1:sat
H255: r20 = mpy(sp.h,r27.l):<<1:rnd:sat
H256: r3 = mpy(r25.h,r5.l):<<1:rnd:sat
H257: r11:10 += mpy(r7.h,r29.h)
H258: r27:26 += mpy(r14.h,r24.h)
H259: r31:30 = mpy(r17.h,r2.h)
H260: r27:26 = mpy(r18.h,r30.h)
H261: r3:2 -= mpy(r19.h,r19.h)
H262: r31:30 -= mpy(r11.h,r4.h)
H263: r15:14 = mpy(r2.h,r2.h):rnd
H264: r5:4 = mpy(r0.h,r31.h):rnd
H265: r5 = mpyi(r5,r18)
H266: r9 = mpyi(r2,r0)
H267: r13 += mpyu(r20.h,r24.l):<<1
H268: r15 += mpyu(r21.h,fp.l):<<1
H269: r6 = mpyu(r11.h,r12.l):<<1
H270: sp = mpyu(r10.h,r3.l):<<1
H271: r29 -= mpyu(r12.h,r28.l):<<1
H272: r11 -= mpyu(r8.h,r25.l):<<1
H273: r31:30 += mpyu(r31.h,r3.l)
H274: r11:10 += mpyu(r14.h,r25.l)
H275: r23:22 = mpyu(r16.h,r5.l)
H276: r13:12 = mpyu(r0.h,r11.l)
H277: r3:2 -= mpyu(r11.h,fp.l)
H278: r9:8 -= mpyu(lr.h,r21.l)
H279: r3 -= add(r1,#-69)
H280: r15 -= add(r31,#-128)
H281: r29:28 = vcmpyi(r27:26,r15:14):<<1:sat
H282: r25:24 = vcmpyi(r27:26,r1:0):<<1:sat
H283: r21:20 += vmpyh(r20,r9)
H284: r1:0 += vmpyh(r29,r26)
H285: r5:4 = vmpyeh(r13:12,r21:20):sat
H286: r23:22 = vmpyeh(r23:22,r19:18):sat
H287: r16 = vraddh(r19:18,r13:12)
H288: r20 = vraddh(r9:8,r17:16)
H289: r7:6 = vrcmpyr(r19:18,r3:2)
H290: r15:14 = vrcmpyr(r21:20,r31:30)
H291: r16 = vrcmpys(r7:6,r27):<<1:rnd:sat
H292: r10 = vrcmpys(r7:6,r6):<<1:rnd:sat
H293: r9 &= or(r7,r16)
H294: r16 &= or(r22,r20)
H295: r10 = add(r28,mpyi(r13,#0))
H296: lr = add(r30,mpyi(r15,#0))
H297: r8 |= xor(r21,fp)
H298: r28 |= xor(r8,r27)
H299: r11:10 = vrmpyweh(r11:10,r19:18):<<1
H300: r25:24 = vrmpyweh(r15:14,r21:20):<<1
H301: r11:10 ^= xor(r13:12,r11:10)
H302: r1:0 ^= xor(r21:20,r9:8)
H303: r3:2 += vrmpybu(r1:0,r11:10)
H304: r11:10 += vrmpybu(r1:0,r29:28)
H305: r13:12 += cmpyiw(r31:30,r19:18*)
H306: r13:12 += cmpyiw(r3:2,r25:24*)
H307: sp = cmpyiw(r9:8,r5:4):<<1:rnd:sat
H308: r18 = cmpyiw(r17:16,r15:14):<<1:rnd:sat
H309: r29:28 = memd(#152120)
H310: r13:12 = memd(#0)
H311: memh(#4602) = r10.h
H312: memh(#0) = r16.h
H313: allocframe(r29,#1968):raw
H314: allocframe(r8,#0):raw
H315: r1 += asl(r5,#26)
H316: r21 += asl(fp,#0)
H317: r13:12 = asl(r15:14,r3)
H318: r23:22 = asl(r7:6,r21)
H319: r13 &= asl(r28,r15)
H320: sp &= asl(r24,r18)
H321: r31:30 &= asr(r11:10,#50)
H322: r27:26 &= asr(r31:30,#0)
H323: r21 -= asr(fp,#20)
H324: r6 -= asr(r13,#0)
H325: r29:28 += asr(r1:0,r20)
H326: r5:4 += asr(r3:2,r29)
H327: r18 -= asr(r24,r13)
H328: r27 -= asr(r11,r28)
H329: r1:0 = decbin(r3:2,r1:0)
H330: r31:30 = decbin(r3:2,r17:16)
H331: r19 = clrbit(r14,#7)
H332: r6 = clrbit(r13,#0)
H333: r27 = extractu(r24,r1:0)
H334: r3 = extractu(r0,r27:26)
H335: r15:14 = lfs(r31:30,r13:12)
H336: r19:18 = lfs(r17:16,r13:12)
H337: r9 += lsl(r13,r9)
H338: r5 += lsl(r11,r19)
H339: r21:20 &= lsr(r5:4,#16)
H340: r25:24 &= lsr(r23:22,#0)
H341: r30 |= lsr(r1,#10)
H342: r24 |= lsr(r21,#0)
H343: r5:4 |= lsr(r27:26,r9)
H344: r27:26 |= lsr(r7:6,r27)
H345: r15:14 = vlsrw(r11:10,r22)
H346: r3:2 = vlsrw(r29:28,r28)
H347: r23 = add(r0,r0) !! if (!p2) memb(r4+#3) = r23.new
H348: r14 = add(r0,r0) !! if (!p0) memb(r4+#0) = r14.new
H349: if (p2) memb(r17+#38) = r15
H350: if (p3) memb(r12+#0) = r30
H351: if (p1) memd(r28+#0) = r29:28
H352: if (p2) memd(r19+#0) = r9:8
H353: if (p1) memh(r19+#124) = r23.h
H354: if (p3) memh(r9+#0) = r16.h
H355: r19 = add(r0,r0) !! if (!p1) memh(r7+#100) = r19.new
H356: r21 = add(r0,r0) !! if (!p0) memh(fp+#0) = r21.new
H357: if (p3) memh(r18+#124) = r19
H358: if (p1) memh(r10+#0) = fp
H359: r3 = add(r0,r0) !! if (!p3) memw(r11+#48) = r3.new
H360: r25 = add(r0,r0) !! if (!p1) memw(r10+#0) = r25.new
H361: if (p1) memw(r22+#28) = r29
H362: if (p2) memw(r5+#0) = r12
H363: r21:20 = shuffob(r29:28,r17:16)
H364: r1:0 = shuffob(r27:26,r27:26)
H365: memb(r11) = r9
H366: memb(r22) = r24
H367: r1 = add(r0,r0) !! memb(r24) = r1.new
H368: r0 = add(r0,r0) !! memb(r17) = r0.new
H369: memd(r0) = r3:2
H370: memd(r18) = r25:24
H371: memh(r19) = r24.h
H372: memh(r7) = r24.h
H373: memh(r12) = r3
H374: memh(sp) = r23
H375: r11 = add(r0,r0) !! memh(r20) = r11.new
H376: r15 = add(r0,r0) !! memh(lr) = r15.new
H377: memw(r22) = lr
H378: memw(r12) = r1
H379: r2 = add(r0,r0) !! memw(fp) = r2.new
H380: r9 = add(r0,r0) !! memw(r27) = r9.new
H381: r16 = tableidxb(r28,#2,#-1)
H382: r17 = tableidxb(r9,#0,#-32)
H383: r4 = togglebit(r16,r8)
H384: r18 = togglebit(lr,r5)
H385: r11 = vrndwh(r25:24)
H386: r13 = vrndwh(r7:6)
H387: r17 = vsatwuh(r21:20)
H388: r13 = vsatwuh(r3:2)
H389: r14 = vtrunehb(r29:28)
H390: sp = vtrunehb(r5:4)
H391: r30 = add(#83,lsr(r30,#27))
H392: r19 = add(#0,lsr(r19,#0))
H393: r11:10 = extract(r27:26,#22,#3)
H394: r25:24 = extract(r25:24,#0,#0)
H395: r16 = or(#158,asl(r16,#2))
H396: r5 = or(#0,asl(r5,#0))
H397: p3 = and(p0,p1) !! if (!p3.new) memb(r1) = r7
H398: p2 = and(p0,p1) !! if (!p2.new) memb(r6) = sp
H399: r25 = add(r0,r0) !! if (p3) memb(r5+r6<<#2) = r25.new
H400: r4 = add(r0,r0) !! if (p2) memb(r24+r8<<#0) = r4.new
H401: p0 = and(p0,p1) !! if (p0.new) memb(r27+#45) = r6
H402: p1 = and(p0,p1) !! if (p1.new) memb(r21+#0) = r9
H403: p1 = and(p0,p1) !! if (!p1.new) memd(r14) = r15:14
H404: p0 = and(p0,p1) !! if (!p0.new) memd(r5) = r3:2
H405: if (!p3) memh(r24+r0<<#2) = r1.h
H406: if (!p2) memh(r23+fp<<#0) = r31.h
H407: p2 = and(p0,p1) !! if (p2.new) memh(r12+#110) = r26.h
H408: p1 = and(p0,p1) !! if (p1.new) memh(r13+#0) = r18.h
H409: p0 = and(p0,p1) !! if (!p0.new) memh(r4) = fp
H410: p3 = and(p0,p1) !! if (!p3.new) memh(r13) = r14
H411: r20 = add(r0,r0) !! if (p1) memh(r7+r29<<#3) = r20.new
H412: r11 = add(r0,r0) !! if (p3) memh(r17+r14<<#0) = r11.new
H413: p0 = and(p0,p1) !! if (p0.new) memh(r14+#124) = r5
H414: p0 = and(p0,p1) !! if (p0.new) memh(r11+#0) = r1
H415: p2 = and(p0,p1) !! if (!p2.new) memw(r16) = r21
H416: p3 = and(p0,p1) !! if (!p3.new) memw(r11) = r5
H417: r26 = add(r0,r0) !! if (p1) memw(r15+r15<<#0) = r26.new
H418: r2 = add(r0,r0) !! if (p2) memw(r30+r1<<#0) = r2.new
H419: p2 = and(p0,p1) !! if (p2.new) memw(r17+#32) = r9
H420: p3 = and(p0,p1) !! if (p3.new) memw(r11+#0) = r23
H421: if (!p0) memb(sp+#56) = #-3
H422: if (!p2) memb(r28+#0) = #-32
H423: memh(r2+#22) = #-110
H424: memh(r30+#0) = #-128
H425: p0 = and(p0,p1) !! if (p0.new) memh(r30+#76) = #12
H426: p3 = and(p0,p1) !! if (p3.new) memh(r5+#0) = #-32
H427: if (p3) memw(r9+#24) = #30
H428: if (p1) memw(sp+#0) = #-32
H429: r0 = add(r0,r0) !! memb(r4+r3<<#1) = r0.new
H430: r0 = add(r0,r0) !! memb(sp+r22<<#0) = r0.new
H431: memh(r16=#37) = r25
H432: memh(r0=#0) = r13
H433: memw(r0<<#1+#44) = r13
H434: memw(fp<<#0+#0) = r9
H435: r17:16 += vrcrotate(r31:30,r27,#2)
H436: r17:16 += vrcrotate(r11:10,r2,#0)
H437: r30 = vasrhub(r27:26,#14):rnd:sat
H438: r14 = vasrhub(r1:0,#0):rnd:sat
H439: r1:0 &= rol(r17:16,#56)
H440: r15:14 &= rol(r11:10,#0)
H441: r21 |= rol(r31,#28)
H442: r0 |= rol(r26,#0)
H443: crswap(r2,sgp0)
H444: dcfetch(r6+#12112)
H445: dcfetch(r0+#0)
H446: r22 = iassignr(r5)
H447: r14 = iassignr(r30)
H448: ictagw(r26,r18)
H449: ictagw(r19,r22)
H450: setprio(p3,r28)
H451: setprio(p1,r21)
H452: r18 = tlbp(r23)
H453: r1 = tlbp(r11)
H454: r31 = l2tagr(r17)
H455: r9 = l2tagr(r4)
H456: l2cleanidx(r1)
H457: tlbinvasid(r1)
H458: dmresume(r3)
H459: r13:12 = add(r22,r31:30)
H460: r15:14 = add(r9,r9:8)
H461: r23:22 = r3:2
H462: r1:0 = r9:8
H463: r5:4 = #108
H464: r5:4 = #-128
H465: p2 = cmp.ge(r28,#0)
H466: p2 = cmp.ge(r1,#-128)
H467: p1 = cmp.geu(r7,#209)
H468: p3 = cmp.geu(r10,#0)
H469: r4 = mpyi(r2,#81)
H470: r17 = mpyi(r28,#255)
H471: r31:30 = asrrnd(r15:14,#1)
H472: r9:8 = asrrnd(r27:26,#0)
H473: r28 = asrrnd(r10,#8)
H474: r19 = asrrnd(r2,#0)
H475: r14 = tableidxd(r6,#11,#-5)
H476: r26 = tableidxd(r20,#0,#-32)
H477: r18 = tableidxh(r31,#0,#24)
H478: r29 = tableidxh(lr,#0,#-32)
H479: r17 = tableidxw(r29,#6,#-1)
H480: r30 = tableidxw(r8,#0,#-32)
H481: r25:24 = vasrh(r21:20,#4):rnd
H482: r13:12 = vasrh(r21:20,#0):rnd
H483: r0 = add(r1,r2) !! r3 = memw(r4+#8)
H484: r2 = #5 !! memw(r1+#0) = r2.new
H485: r2 = ##0x12345 !! r3 = #6 !! memw(r1+#0) = r2.new
H486: r2 = #5 !! r3 = #6 !! r4 = #7 !! memw(r1+#0) = r2.new
H487: endloop0 !! r0 = r1 !! r2 = r3
H488: endloop1 !! r0 = r1 !! r2 = r3 !! r4 = r5
H489: endloop01 !! r0 = r1 !! r2 = r3 !! r4 = r5
H490: endloop0 !! r0 = ##0x12345 !! r2 = r3
H491: endloop0 !! r0 = r1
H492: endloop1 !! r0 = r1 !! r2 = r3
H493: r0 = memw(r1+#100000)
H494: r0 = memw(r1+##8)
H495: r1:0 = combine(#2,#300)
H496: r1:0 = combine(#200,#3)
H497: r1:0 = #-129
H498: r1:0 = ##5
H499: r0 = memw(r1)
H500: deallocframe
H501: allocframe(#16)
H502: if (p0) dealloc_return
H503: p0 = cmp.eq(r1,#-1) \; if (p0.new) jump:nt H503
H504: r20 = #22 \; jump H504
H505: if (p1) jump ##H505
H506: r0 = add(pc,#5)
